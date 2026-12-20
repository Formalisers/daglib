/-
  DAGlib.Order.Width: the width of a DAG, certified.

  `running_le_width` (Antichain.lean) says no feasible schedule runs more
  tasks at once than the largest antichain. This module makes that number
  computable without trusting the program that finds it:

  * an UPPER bound is a list of walks (each step goes to a dependency) that
    together visit every task with work left. Two tasks on one walk are
    comparable, so an antichain meets each walk at most once
    (`antichain_le_walks`): k walks bound every antichain, and so every
    schedule (`running_le_walks`), by k.
  * a LOWER bound is an antichain, certified by giving each member a set
    closed under dependencies that holds the member's dependencies and no
    other member (`antichain_of_cert`): whatever a member reaches is inside
    its set, so it reaches no other member.

  `WidthCert.check` decides both, and `check_spec` proves that when it says
  yes the antichain has exactly as many members as there are walks: that
  number is the width (Dilworth), and it caps useful parallel agents. Finding
  the certificate (matching, König) lives in DAGlibTools.Width and is not
  trusted: a certificate that fails `check` is never reported.
-/
import DAGlib.Order.Antichain

namespace DAGlib
namespace DAG

variable {α : Type} (g : DAG α)

/-! ### Walks: every two of their vertices are comparable -/

/-- Each next vertex is a dependency of the previous one. -/
def walkB : List (Fin g.n) → Bool
  | a :: b :: r => decide (b ∈ g.deps a) && walkB (b :: r)
  | _ => true

theorem walkB_tail {a : Fin g.n} {r : List (Fin g.n)} (h : g.walkB (a :: r) = true) :
    g.walkB r = true := by
  cases r with
  | nil => rfl
  | cons b r => simp only [walkB, Bool.and_eq_true] at h; exact h.2

theorem walk_reach_head : ∀ {a : Fin g.n} {r : List (Fin g.n)},
    g.walkB (a :: r) = true → ∀ v ∈ r, g.Reach a v
  | _, [], _, _, hv => absurd hv List.not_mem_nil
  | a, b :: r, h, v, hv => by
    simp only [walkB, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact .step h.1
    · exact .trans h.1 (walk_reach_head h.2 v hv)

theorem walk_comparable : ∀ {p : List (Fin g.n)}, g.walkB p = true →
    ∀ {u v : Fin g.n}, u ∈ p → v ∈ p → u ≠ v → g.Reach u v ∨ g.Reach v u
  | [], _, _, _, hu, _, _ => absurd hu List.not_mem_nil
  | a :: r, hp, u, v, hu, hv, hne => by
    rcases List.mem_cons.mp hu with hua | hur
    · rcases List.mem_cons.mp hv with hva | hvr
      · exact absurd (hua.trans hva.symm) hne
      · subst hua; exact Or.inl (g.walk_reach_head hp v hvr)
    · rcases List.mem_cons.mp hv with hva | hvr
      · subst hva; exact Or.inr (g.walk_reach_head hp u hur)
      · exact walk_comparable (g.walkB_tail hp) hur hvr hne

/-! ### Antichains meet each walk at most once -/

theorem isAntichain_mono {S T : List (Fin g.n)} (hS : g.IsAntichain S) (h : ∀ x ∈ T, x ∈ S) :
    g.IsAntichain T :=
  fun u hu v hv => hS u (h u hu) v (h v hv)

theorem nodup_filter {β : Type} (p : β → Bool) : ∀ {l : List β}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    rw [List.nodup_cons] at h
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.nodup_cons]
      exact ⟨fun hm => h.1 (List.mem_filter.mp hm).1, nodup_filter p h.2⟩
    · rw [List.filter_cons_of_neg hp]; exact nodup_filter p h.2

theorem length_filter_split {β : Type} (p : β → Bool) : ∀ l : List β,
    l.length = (l.filter p).length + (l.filter fun x => !p x).length
  | [] => rfl
  | a :: l => by
    have ih := length_filter_split p l
    by_cases hp : p a = true
    · simp [hp]; omega
    · simp [hp]; omega

theorem antichain_walk_le_one {S p : List (Fin g.n)} (hS : S.Nodup) (hA : g.IsAntichain S)
    (hp : g.walkB p = true) : (S.filter fun x => decide (x ∈ p)).length ≤ 1 := by
  have hmem : ∀ x ∈ S.filter (fun x => decide (x ∈ p)), x ∈ S ∧ x ∈ p := fun x hx => by
    have := List.mem_filter.mp hx; exact ⟨this.1, of_decide_eq_true this.2⟩
  have hnd := nodup_filter (fun x => decide (x ∈ p)) hS
  generalize S.filter (fun x => decide (x ∈ p)) = T at hmem hnd
  match T, hmem, hnd with
  | [], _, _ => exact Nat.zero_le _
  | [_], _, _ => exact Nat.le_refl _
  | a :: b :: _, hmem, hnd =>
    exfalso
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have ha := hmem a (List.mem_cons_self ..)
    have hb := hmem b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    rcases g.walk_comparable hp ha.2 hb.2 hab with h | h
    · exact hA a ha.1 b hb.1 h
    · exact hA b hb.1 a ha.1 h

/-- k walks covering an antichain's members bound its size by k. -/
theorem antichain_le_walks : ∀ (ws : List (List (Fin g.n))), (∀ p ∈ ws, g.walkB p = true) →
    ∀ S : List (Fin g.n), S.Nodup → g.IsAntichain S → (∀ x ∈ S, ∃ p ∈ ws, x ∈ p) →
    S.length ≤ ws.length
  | [], _, S, _, _, hcov => by
    cases S with
    | nil => exact Nat.le_refl _
    | cons x _ => obtain ⟨_, hp, _⟩ := hcov x (List.mem_cons_self ..); exact absurd hp List.not_mem_nil
  | p :: ws, hw, S, hS, hA, hcov => by
    have h1 := g.antichain_walk_le_one hS hA (hw p (List.mem_cons_self ..))
    have h2 := antichain_le_walks ws (fun q hq => hw q (List.mem_cons_of_mem _ hq))
      (S.filter fun x => !decide (x ∈ p)) (nodup_filter _ hS)
      (g.isAntichain_mono hA fun x hx => (List.mem_filter.mp hx).1)
      (fun x hx => by
        obtain ⟨hxS, hxp⟩ := List.mem_filter.mp hx
        obtain ⟨q, hq, hxq⟩ := hcov x hxS
        rcases List.mem_cons.mp hq with rfl | hq
        · simp [hxq] at hxp
        · exact ⟨q, hq, hxq⟩)
    have := length_filter_split (fun x => decide (x ∈ p)) S
    simp only [List.length_cons]; omega

/-- Walks that visit every task with work left cap every feasible schedule. -/
theorem running_le_walks (dur : Fin g.n → Nat) {s : g.Schedule} (hs : g.Feasible dur s)
    (ws : List (List (Fin g.n))) (hw : ∀ p ∈ ws, g.walkB p = true)
    (hcov : ∀ v, 0 < dur v → ∃ p ∈ ws, v ∈ p) (t : Nat) : g.running dur s t ≤ ws.length := by
  rw [g.running_eq_length_active]
  refine g.antichain_le_walks ws hw _ (nodup_filter _ (nodup_finRange g.n))
    (g.active_antichain dur hs t) fun x hx => hcov x ?_
  simp only [activeAt, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
  omega

/-! ### Antichains, certified by dependency-closed sets -/

/-- `X` is closed under dependencies. -/
def closedB (X : Fin g.n → Bool) : Bool :=
  (List.finRange g.n).all fun x => !X x || (g.deps x).all X

theorem reach_mem_of_closed {X : Fin g.n → Bool} (hX : g.closedB X = true) {x b : Fin g.n}
    (h : g.Reach x b) : (∀ d ∈ g.deps x, X d = true) → X b = true := by
  induction h with
  | step hd => exact fun hx => hx _ hd
  | @trans v d w hd _ ih =>
    intro hx
    apply ih
    have hc := List.all_eq_true.mp hX d (List.mem_finRange d)
    simp only [hx _ hd, Bool.not_true, Bool.false_or, List.all_eq_true] at hc
    exact hc

/-- Each member `a` comes with `X a`: closed under dependencies, holding `a`'s
    dependencies, and holding no member. -/
def antichainCertB (S : List (Fin g.n)) (X : Fin g.n → Fin g.n → Bool) : Bool :=
  S.all fun a => g.closedB (X a) && (g.deps a).all (X a) && S.all fun b => !X a b

theorem antichain_of_cert {S : List (Fin g.n)} {X : Fin g.n → Fin g.n → Bool}
    (h : g.antichainCertB S X = true) : g.IsAntichain S := by
  intro u hu v hv hr
  have ha := List.all_eq_true.mp h u hu
  simp only [Bool.and_eq_true, List.all_eq_true] at ha
  obtain ⟨⟨hcl, hdeps⟩, hnone⟩ := ha
  have hin := g.reach_mem_of_closed hcl hr hdeps
  have hout := hnone v hv
  rw [hin] at hout
  exact absurd hout (by decide)

/-! ### The certificate and its check -/

/-- What the (untrusted) finder hands over. -/
structure WidthCert where
  antichain : List (Fin g.n)
  walks     : List (List (Fin g.n))
  down      : Fin g.n → Fin g.n → Bool

/-- Decides everything `check_spec` needs: a duplicate-free, certified
    antichain of tasks with work left, walks covering every such task, and
    as many walks as antichain members. -/
def WidthCert.check (dur : Fin g.n → Nat) (c : WidthCert g) : Bool :=
  decide c.antichain.Nodup && g.antichainCertB c.antichain c.down &&
  c.antichain.all (fun v => decide (0 < dur v)) &&
  c.walks.all g.walkB &&
  (List.finRange g.n).all (fun v => dur v == 0 || c.walks.any fun p => decide (v ∈ p)) &&
  c.antichain.length == c.walks.length

/-- A passing certificate gives the width exactly: its antichain is one of
    that size, no antichain of tasks with work left is larger, and no
    feasible schedule ever runs more tasks at once. -/
theorem WidthCert.check_spec (dur : Fin g.n → Nat) (c : WidthCert g) (h : c.check g dur = true) :
    (c.antichain.Nodup ∧ g.IsAntichain c.antichain ∧ (∀ v ∈ c.antichain, 0 < dur v)) ∧
    (∀ S : List (Fin g.n), S.Nodup → g.IsAntichain S → (∀ v ∈ S, 0 < dur v) →
      S.length ≤ c.antichain.length) ∧
    (∀ s : g.Schedule, g.Feasible dur s → ∀ t, g.running dur s t ≤ c.antichain.length) := by
  simp only [WidthCert.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hnd, hcert⟩, hpos⟩, hwalk⟩, hcov⟩, hlen⟩ := h
  have hw : ∀ p ∈ c.walks, g.walkB p = true := List.all_eq_true.mp hwalk
  have hcov' : ∀ v, 0 < dur v → ∃ p ∈ c.walks, v ∈ p := fun v hv => by
    have := List.all_eq_true.mp hcov v (List.mem_finRange v)
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, decide_eq_true_eq] at this
    rcases this with h0 | h1
    · omega
    · exact h1
  refine ⟨⟨hnd, g.antichain_of_cert hcert, fun v hv => of_decide_eq_true (List.all_eq_true.mp hpos v hv)⟩,
    fun S hS hA hP => ?_, fun s hs t => ?_⟩
  · rw [hlen]; exact g.antichain_le_walks c.walks hw S hS hA fun x hx => hcov' x (hP x hx)
  · rw [hlen]; exact g.running_le_walks dur hs c.walks hw hcov' t

end DAG
end DAGlib
