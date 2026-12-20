/-
  DAGlib.Core.Complete: ingestion never rejects a well-formed ordered input.

  `DAG.ofOrdered` is sound by construction (it can only return a DAG whose
  acyclicity is a field). `ofOrdered_isSome` is the other direction: if ids
  are unique and every dependency names an id that appears EARLIER in the
  list, the input is accepted. So a `none` from `ofOrdered` always means the
  input was genuinely ill-formed (duplicate, dangling or out-of-order id).
-/
import DAGlib.Core.Build

namespace DAGlib

theorem mapM_isSome {γ δ : Type} (f : γ → Option δ) :
    ∀ l : List γ, (∀ x ∈ l, (f x).isSome) → (l.mapM f).isSome
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x (List.mem_cons_self ..))
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp
      (mapM_isSome f xs fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.mapM_cons, hy, hr]
    rfl

theorem mapM_eq_some {γ δ : Type} (f : γ → Option δ) :
    ∀ (l : List γ) (r : List δ), l.mapM f = some r →
      ∃ h : r.length = l.length, ∀ k (hk : k < l.length), f l[k] = some (r[k]'(h ▸ hk))
  | [], r, h => by
    rw [List.mapM_nil] at h
    cases h
    exact ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | x :: xs, r, h => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => rw [hx] at h; cases h
    | some y =>
      cases hxs : xs.mapM f with
      | none => rw [hx, hxs] at h; cases h
      | some ys =>
        rw [hx, hxs] at h
        cases h
        obtain ⟨hlen, hall⟩ := mapM_eq_some f xs ys hxs
        refine ⟨by simp [hlen], ?_⟩
        intro k hk
        cases k with
        | zero => exact hx
        | succ k => exact hall k (by simp at hk; omega)

/-- The first occurrence is no later than any occurrence. -/
theorem firstIndex_le {β : Type} [DecidableEq β] :
    ∀ (ids : List β) (j : Nat) (hj : j < ids.length),
      ∃ j', j' ≤ j ∧ firstIndex? ids ids[j] = some j'
  | [], j, hj => absurd hj (Nat.not_lt_zero _)
  | y :: ys, j, hj => by
    by_cases hy : y = (y :: ys)[j]
    · refine ⟨0, Nat.zero_le _, ?_⟩
      rw [← hy]
      simp [firstIndex?]
    · cases j with
      | zero => exact absurd rfl hy
      | succ j =>
        have hj' : j < ys.length := by simp at hj; omega
        obtain ⟨j', hle, hf⟩ := firstIndex_le ys j hj'
        refine ⟨j' + 1, by omega, ?_⟩
        have hy' : ¬ y = ys[j] := by simpa using hy
        simp [firstIndex?, hy', hf]

theorem firstIndex_lt_length {β : Type} [DecidableEq β] :
    ∀ (ids : List β) (x : β) (i : Nat), firstIndex? ids x = some i → i < ids.length
  | [], _, _, h => by simp [firstIndex?] at h
  | y :: ys, x, i, h => by
    simp only [firstIndex?] at h
    split at h
    · cases h; simp
    · obtain ⟨i', hi', rfl⟩ := Option.map_eq_some_iff.mp h
      have := firstIndex_lt_length ys x i' hi'
      simp; omega

theorem resolve_eq_some {β : Type} [DecidableEq β] {ids : List β} {x : β} {v : Fin ids.length}
    (h : resolve ids x = some v) : firstIndex? ids x = some v.val := by
  unfold resolve at h
  split at h
  · cases h
  · rename_i i hi
    split at h
    · cases h; exact hi
    · cases h

/-- If `x` occurs at an index below `i`, it resolves below `i`. -/
theorem resolve_lt {β : Type} [DecidableEq β] {ids : List β} {j i : Nat} (hj : j < ids.length)
    (hji : j < i) : ∃ v, resolve ids ids[j] = some v ∧ v.val < i := by
  obtain ⟨j', hle, hf⟩ := firstIndex_le ids j hj
  have hlt := firstIndex_lt_length _ _ _ hf
  exact ⟨⟨j', hlt⟩, by simp [resolve, hf, hlt], by simp; omega⟩

/-- Completeness of ingestion: unique ids, and every dependency naming an id
    that appears earlier, imply acceptance. -/
theorem ofOrdered_isSome {β : Type} [DecidableEq β] (nodes : List (β × List β))
    (hnd : (nodes.map (·.1)).Nodup)
    (hearlier : ∀ i (hi : i < nodes.length), ∀ d ∈ nodes[i].2,
      ∃ j, ∃ (hj : j < i), (nodes[j]'(by omega)).1 = d) :
    (DAG.ofOrdered nodes).isSome := by
  -- every dependency resolves, to an index below its node
  have hres : ∀ (i : Nat) (hi : i < nodes.length), ∀ d ∈ nodes[i].2,
      ∃ v, resolve (nodes.map (·.1)) d = some v ∧ v.val < i := by
    intro i hi d hd
    obtain ⟨j, hj, rfl⟩ := hearlier i hi d hd
    have := resolve_lt (ids := nodes.map (·.1)) (j := j) (i := i) (by simp; omega) hj
    simpa using this
  unfold DAG.ofOrdered
  simp only [hnd, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
  split
  · rename_i hnone
    exfalso
    revert hnone
    refine Option.ne_none_iff_isSome.mpr (mapM_isSome _ _ fun v _ => mapM_isSome _ _ fun d hd => ?_)
    have hv : v.val < nodes.length := by simpa using v.isLt
    obtain ⟨w, hw, -⟩ := hres v.val hv d hd
    simp [hw]
  · rename_i resolved hsome
    obtain ⟨hlen, hall⟩ := mapM_eq_some _ _ _ hsome
    have hlen' : resolved.length = (nodes.map (·.1)).length := by simpa using hlen
    rw [dif_pos hlen', dif_pos]
    · rfl
    · intro v d hd
      have hv : v.val < nodes.length := by simpa using v.isLt
      have hk := hall v.val (by simpa using v.isLt)
      simp only [List.getElem_finRange, Fin.coe_cast] at hk
      obtain ⟨hlen2, hall2⟩ := mapM_eq_some _ _ _ hk
      obtain ⟨k, hk', hkd⟩ := List.getElem_of_mem hd
      have hr := hall2 k (by rw [← hlen2]; exact hk')
      obtain ⟨w, hw, hwlt⟩ := hres v.val hv _ (List.getElem_mem _)
      rw [hw] at hr
      cases hr
      rw [← hkd]
      exact hwlt

end DAGlib
