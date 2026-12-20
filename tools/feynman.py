#!/usr/bin/env python3
"""feynman.py: draw a DAGlib workflow diagram (docs/contract/feynman-workflow.schema.json) as a
self-contained HTML page in the Feynman-diagram notation.

    tools/feynman.py <workflow.json> [-o out.html] [--root REPO_ROOT] [--no-verify-sources]

Notation. Time runs left to right.
  edge  = who decides:  solid = code, wavy blue = the model, dashed orange = a human, dotted = asleep or waiting
  node  = the effect:   open circle = reads the world, black diamond = changes it reversibly,
                        red diamond = changes it irreversibly, orange ring = temporary trust (duration),
                        bar = stops, open square = waits

A VIEW layer only (nothing here decides anything):
  * the verdict is whatever `feynman-check` (the kernel-checked `DAGlib.Workflow.Feynman` invariant
    OutboundNeedsPerson) answers; a failing path is drawn red with its witness edges listed;
  * every node and edge cites `path::symbol`, and this script refuses to draw a diagram whose
    citation points at a file that does not exist or a symbol that does not occur in it
    (--no-verify-sources skips that, for a checkout without the cited files).
Stdlib only. Colours were run through the dataviz validator (light and dark); every distinction is
also carried by line style or shape, never by colour alone.
"""
from __future__ import annotations

import argparse
import html
import json
import math
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BIN = ROOT / ".lake/build/bin/feynman-check"
REPO_ROOT = ROOT

COL_W, ROW_H, PAD_L, PAD_T, PAD_B, PAD_R = 210, 112, 70, 70, 80, 90


# ---------------------------------------------------------------- checks
def run_check(path: Path) -> dict:
    if not BIN.exists():
        raise SystemExit(f"{BIN} missing: run `lake build` first (the verdict comes from the kernel-checked tool)")
    r = subprocess.run([str(BIN), str(path)], capture_output=True, text=True)
    if r.returncode != 0:
        raise SystemExit(f"feynman-check refused the diagram: {r.stderr.strip()}")
    return json.loads(r.stdout)


def verify_sources(wf: dict, root: Path) -> list[str]:
    bad, cache = [], {}
    cites = [("node " + n["id"], n["source"]) for n in wf["nodes"]] + \
            [(f"edge {e['from']}->{e['to']}", e["source"]) for e in wf["edges"]]
    for who, cite in cites:
        file, _, sym = cite.partition("::")
        p = root / file
        if not p.is_file():
            bad.append(f"{who}: {file} does not exist")
            continue
        text = cache.setdefault(p, p.read_text(errors="replace"))
        if sym.split()[0] not in text:
            bad.append(f"{who}: {sym!r} not found in {file}")
    return bad


# ---------------------------------------------------------------- layout
def layout(wf: dict) -> dict[str, tuple[int, int]]:
    ids = [n["id"] for n in wf["nodes"]]
    out: dict[str, list[str]] = {i: [] for i in ids}
    inc: dict[str, list[str]] = {i: [] for i in ids}
    for e in wf["edges"]:
        out[e["from"]].append(e["to"])
        inc[e["to"]].append(e["from"])
    depth: dict[str, int] = {}

    def d(n: str, seen: tuple = ()) -> int:
        if n in depth:
            return depth[n]
        if n in seen:                      # a cycle: the checker fails it closed; just draw it
            return 0
        depth[n] = 0 if not inc[n] else 1 + max(d(p, seen + (n,)) for p in inc[n])
        return depth[n]
    for i in ids:
        d(i)
    size: dict[str, int] = {}

    def reach(n: str, seen: frozenset = frozenset()) -> frozenset:
        acc = {n}
        for c in out[n]:
            if c not in seen and c != n:
                acc |= reach(c, seen | {n})
        return frozenset(acc)
    for i in ids:
        size[i] = len(reach(i))
    for i in ids:                          # the trunk continues through the biggest subtree; stops peel off
        out[i].sort(key=lambda c: -size[c])
    row: dict[str, int] = {}
    maxcol: dict[int, int] = {}

    def claim(n: str, r: int) -> None:
        row[n] = r
        maxcol[r] = max(maxcol.get(r, -1), depth[n])
    nsrc = 0
    for i in sorted(ids, key=lambda i: depth[i]):       # column order: a row is reused once it is clear to the left
        if i not in row:
            claim(i, max(maxcol, default=-1) + 1 if nsrc else 0)
            nsrc += 1
        pc, pr = depth[i], row[i]
        trunk = True
        for c in out[i]:
            if c in row or depth[c] != depth[i] + 1:   # a node is placed by its longest-path parent
                continue
            if trunk and maxcol.get(pr, -1) < depth[c]:
                claim(c, pr)
            else:
                r = pr + 1
                while maxcol.get(r, -1) >= pc:
                    r += 1
                claim(c, r)
            trunk = False
    return {i: (depth[i], row[i]) for i in ids}


# ---------------------------------------------------------------- geometry
def bez(p0, p1, p2, p3, t):
    u = 1 - t
    return (u**3 * p0[0] + 3 * u * u * t * p1[0] + 3 * u * t * t * p2[0] + t**3 * p3[0],
            u**3 * p0[1] + 3 * u * u * t * p1[1] + 3 * u * t * t * p2[1] + t**3 * p3[1])


def curve(a, b, trim_a=9, trim_b=9):
    """Cubic from a to b with horizontal tangents; returns the control points."""
    (x1, y1), (x2, y2) = a, b
    x1 += trim_a
    x2 -= trim_b
    dx = max(40.0, (x2 - x1) * 0.5)
    if y1 == y2:
        if x2 - x1 > 2 * COL_W - 40:        # skips a column: arc over the nodes it passes
            c = (30 + 0.12 * (x2 - x1)) / 0.75
            return (x1, y1), (x1 + 0.15 * (x2 - x1), y1 - c), (x2 - 0.15 * (x2 - x1), y1 - c), (x2, y2)
        return (x1, y1), (x1 + (x2 - x1) / 3, y1), (x1 + 2 * (x2 - x1) / 3, y2), (x2, y2)
    return (x1, y1), (x1 + dx, y1), (x2 - dx, y2), (x2, y2)


def sample(pts, n=160):
    return [bez(*pts, i / n) for i in range(n + 1)]


def poly_d(points):
    return "M" + " L".join(f"{x:.1f},{y:.1f}" for x, y in points)


def wavy(points, amp=4.2, lam=13.0):
    out, s = [], 0.0
    for i, (x, y) in enumerate(points):
        if i:
            s += math.hypot(x - points[i - 1][0], y - points[i - 1][1])
        a, b = points[max(i - 1, 0)], points[min(i + 1, len(points) - 1)]
        tx, ty = b[0] - a[0], b[1] - a[1]
        n = math.hypot(tx, ty) or 1.0
        nx, ny = -ty / n, tx / n
        total = 1.0
        env = min(1.0, i / 6, (len(points) - 1 - i) / 6) * total
        o = amp * env * math.sin(2 * math.pi * s / lam)
        out.append((x + nx * o, y + ny * o))
    return out


def wrap(text: str, width: int, maxlines: int = 4) -> list[str]:
    words, lines, cur = text.split(), [], ""
    for w in words:
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + " " + w).strip()
    if cur:
        lines.append(cur)
    if len(lines) > maxlines:
        lines = lines[:maxlines]
        lines[-1] = lines[-1][: max(0, width - 1)].rstrip() + "…"
    return lines


def esc(s: str) -> str:
    return html.escape(s, quote=True)


# ---------------------------------------------------------------- svg
def node_svg(n: dict, x: float, y: float, bad: bool) -> str:
    e = n["effect"]
    t = f"<title>{esc(n['label'])} ({e}) · {esc(n['source'])}</title>"
    if e == "read":
        g = f'<circle class="nd ring" cx="{x}" cy="{y}" r="7.5"/>'
    elif e == "reversible":
        g = f'<path class="nd ink" d="M{x},{y-9} L{x+9},{y} L{x},{y+9} L{x-9},{y}Z"/>'
    elif e == "irreversible":
        g = f'<path class="nd red" d="M{x},{y-11} L{x+11},{y} L{x},{y+11} L{x-11},{y}Z"/>'
    elif e == "trust":
        g = f'<circle class="nd trust" cx="{x}" cy="{y}" r="8.5"/>'
    elif e == "stop":
        g = f'<path class="nd bar" d="M{x},{y-13} L{x},{y+13}"/>'
    else:
        g = f'<rect class="nd sq" x="{x-7}" y="{y-7}" width="14" height="14"/>'
    halo = f'<circle class="halo" cx="{x}" cy="{y}" r="19"/>' if bad else ""
    lines = wrap(n["label"], 24, 4)
    if e == "trust":
        lines.append(f"trust {n['hours']} h")
    ty = y + 25
    text = "".join(f'<tspan x="{x}" dy="{0 if i == 0 else 13}">{esc(l)}</tspan>' for i, l in enumerate(lines))
    return f'<g class="node">{t}{halo}{g}<text class="nl" x="{x}" y="{ty}" text-anchor="middle">{text}</text></g>'


def edge_svg(e: dict, a, b, bad: bool) -> str:
    pts = curve(a, b)
    s = sample(pts)
    d = e["decider"]
    cls = {"code": "e-code", "model": "e-model", "human": "e-human", "wait": "e-wait"}[d] + (" e-bad" if bad else "")
    path = poly_d(wavy(s)) if d == "model" else poly_d(s)
    mid = bez(*pts, 0.5 if a[1] == b[1] else 0.78)   # fan-out labels sit near their own target, not in a pile at the fork
    lines = wrap(e["label"], 22, 4)
    n = len(lines)
    ly = mid[1] - 10 - 12 * (n - 1)
    anchor_cls = {"code": "tl-code", "model": "tl-model", "human": "tl-human", "wait": "tl-wait"}[d]
    text = "".join(f'<tspan x="{mid[0]:.1f}" dy="{0 if i == 0 else 12}">{esc(l)}</tspan>' for i, l in enumerate(lines))
    # an arrow head so direction survives the curve, not just left-to-right time
    ex, ey = s[-1]
    px, py = s[-4]
    ang = math.atan2(ey - py, ex - px)
    ah = [(ex, ey), (ex - 7 * math.cos(ang - 0.45), ey - 7 * math.sin(ang - 0.45)),
          (ex - 7 * math.cos(ang + 0.45), ey - 7 * math.sin(ang + 0.45))]
    head = f'<path class="ah {cls}" d="{poly_d(ah)}Z"/>'
    tip = f"<title>{esc(d)}: {esc(e['label'])} · {esc(e['source'])}</title>"
    return (f'<g class="edge">{tip}<path class="edge-line {cls}" d="{path}"/>{head}'
            f'<text class="el {anchor_cls}" x="{mid[0]:.1f}" y="{ly:.1f}" text-anchor="middle">{text}</text></g>')


def svg(wf: dict, pos: dict, report: dict) -> tuple[str, int, int]:
    bad_nodes = {v["node"] for v in report["violations"]}
    bad_edges = {(p["from"], p["to"]) for v in report["violations"] for p in v["path"]}
    xy = {i: (PAD_L + c * COL_W, PAD_T + r * ROW_H) for i, (c, r) in pos.items()}
    W = PAD_L + (max(c for c, _ in pos.values())) * COL_W + PAD_R
    H = PAD_T + (max(r for _, r in pos.values())) * ROW_H + PAD_B
    top = min(min(y for _, y in sample(curve(xy[e["from"]], xy[e["to"]]))) for e in wf["edges"]) if wf["edges"] else PAD_T
    shift = max(0, int(64 - top))
    H += shift
    edges = "".join(edge_svg(e, xy[e["from"]], xy[e["to"]], (e["from"], e["to"]) in bad_edges) for e in wf["edges"])
    nodes = "".join(node_svg(n, *xy[n["id"]], n["id"] in bad_nodes) for n in wf["nodes"])
    arrow = (f'<text class="time" x="12" y="{H-14}">time →</text>'
             f'<path class="timeline" d="M60,{H-18} L{W-20},{H-18}"/>')
    body = (f'<svg class="dia" role="img" aria-label="{esc(wf["title"])}: workflow diagram, time runs left to right" '
            f'width="{W}" height="{H}" viewBox="0 0 {W} {H}">{arrow}<g transform="translate(0,{shift})">{edges}{nodes}</g></svg>')
    return body, W, H


# ---------------------------------------------------------------- page
CSS = """
:root{--bg:#fcfcfb;--panel:#f4f4f1;--ink:#1a1a19;--ink2:#4a4a46;--muted:#6b6b66;--line:#d9d9d3;
--blue:#1d4fb8;--orange:#b45309;--red:#c8231b;--green:#1a7f37;--grey:#6b6b66}
@media (prefers-color-scheme:dark){:root:not([data-theme="light"]){color-scheme:dark;--bg:#1a1a19;--panel:#232321;--ink:#f1f1ee;--ink2:#c9c9c4;--muted:#9a9a94;--line:#3a3a37;
--blue:#5a82e0;--orange:#d27a20;--red:#ee5a4f;--green:#4cc27a;--grey:#9a9a94}}
:root[data-theme="dark"]{color-scheme:dark;--bg:#1a1a19;--panel:#232321;--ink:#f1f1ee;--ink2:#c9c9c4;--muted:#9a9a94;--line:#3a3a37;
--blue:#5a82e0;--orange:#d27a20;--red:#ee5a4f;--green:#4cc27a;--grey:#9a9a94}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--ink);font:15px/1.5 system-ui,-apple-system,"Segoe UI",Roboto,sans-serif}
main{max-width:1180px;margin:0 auto;padding-inline:16px;padding-block:20px 48px}
h1{font-size:1.5rem;margin:.2em 0 .2em;line-height:1.2}
.sub{color:var(--ink2);margin:0 0 14px;max-width:70ch}
.verdict{border:1px solid var(--line);border-left-width:6px;border-radius:8px;background:var(--panel);padding:12px 14px;margin:0 0 14px}
.verdict.pass{border-left-color:var(--green)}.verdict.fail{border-left-color:var(--red)}
.verdict b{font-size:1.02rem}.verdict p{margin:.35em 0 0;color:var(--ink2)}
.tag{display:inline-block;font-weight:700;font-size:.78rem;letter-spacing:.04em;padding:1px 8px;border-radius:99px;margin-right:6px;border:1px solid currentColor}
.pass .tag{color:var(--green)}.fail .tag{color:var(--red)}
.legend{display:flex;flex-wrap:wrap;gap:6px 18px;font-size:.84rem;color:var(--ink2);padding:10px 12px;border:1px solid var(--line);border-radius:8px;background:var(--panel);margin:0 0 12px}
.legend span{display:inline-flex;align-items:center;gap:6px;white-space:nowrap}
.legend svg{display:block}
.scroll{overflow-x:auto;border:1px solid var(--line);border-radius:8px;background:var(--panel);-webkit-overflow-scrolling:touch}
.hint{font-size:.8rem;color:var(--muted);margin:6px 2px 18px}
svg.dia{display:block}
.edge-line{fill:none;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
.e-code{stroke:var(--ink)}.e-model{stroke:var(--blue)}.e-human{stroke:var(--orange);stroke-dasharray:7 5}.e-wait{stroke:var(--grey);stroke-dasharray:1.5 6}
.ah{stroke:none}.ah.e-code{fill:var(--ink)}.ah.e-model{fill:var(--blue)}.ah.e-human{fill:var(--orange)}.ah.e-wait{fill:var(--grey)}
.e-bad.edge-line{stroke-width:3.2}.e-bad{filter:drop-shadow(0 0 3px var(--red))}
.el,.nl{paint-order:stroke;stroke:var(--panel);stroke-width:4px;stroke-linejoin:round}
.el{font-size:10.5px;fill:var(--ink2)}
.nl{font-size:11.5px;fill:var(--ink)}
.nd.ring{fill:var(--bg);stroke:var(--ink);stroke-width:2}
.nd.ink{fill:var(--ink)}.nd.red{fill:var(--red)}
.nd.trust{fill:var(--bg);stroke:var(--orange);stroke-width:3}
.nd.bar{stroke:var(--ink);stroke-width:4;stroke-linecap:round}
.nd.sq{fill:var(--bg);stroke:var(--orange);stroke-width:2}
.halo{fill:none;stroke:var(--red);stroke-width:2.5;stroke-dasharray:4 3}
.time{font-size:11px;fill:var(--muted)}.timeline{stroke:var(--line);stroke-width:1.5}
h2{font-size:1.05rem;margin:26px 0 8px}
.tbl{overflow-x:auto;border:1px solid var(--line);border-radius:8px}
table{border-collapse:collapse;width:100%;min-width:760px;font-size:.84rem}
th,td{text-align:left;padding:7px 10px;border-bottom:1px solid var(--line);vertical-align:top}
th{background:var(--panel);font-weight:600}tr:last-child td{border-bottom:0}
.chip{font-weight:600;white-space:nowrap}
.c-code{color:var(--ink)}.c-model{color:var(--blue)}.c-human{color:var(--orange)}.c-wait{color:var(--grey)}
code{font:12px ui-monospace,SFMono-Regular,Menlo,monospace;color:var(--ink2);word-break:break-all}
tr.bad td{background:color-mix(in srgb,var(--red) 10%,transparent)}
.foot{color:var(--muted);font-size:.78rem;margin-top:22px}
"""

LEGEND = """
<div class="legend" aria-label="legend">
<span><svg width="44" height="10"><path d="M2,5 L42,5" class="edge-line e-code"/></svg>code decides</span>
<span><svg width="44" height="12"><path class="edge-line e-model" d="@WAVE@"/></svg>the model decides</span>
<span><svg width="44" height="10"><path d="M2,5 L42,5" class="edge-line e-human"/></svg>a human decides</span>
<span><svg width="44" height="10"><path d="M2,5 L42,5" class="edge-line e-wait"/></svg>asleep, waiting</span>
<span><svg width="18" height="18"><circle class="nd ring" cx="9" cy="9" r="7.5"/></svg>reads the world</span>
<span><svg width="20" height="20"><path class="nd ink" d="M10,1 L19,10 L10,19 L1,10Z"/></svg>changes it, can be undone</span>
<span><svg width="24" height="24"><path class="nd red" d="M12,1 L23,12 L12,23 L1,12Z"/></svg>changes it, cannot be undone</span>
<span><svg width="20" height="20"><circle class="nd trust" cx="10" cy="10" r="8.5"/></svg>temporary trust (with a duration)</span>
<span><svg width="14" height="28"><path class="nd bar" d="M7,2 L7,26"/></svg>stops</span>
<span><svg width="18" height="18"><rect class="nd sq" x="2" y="2" width="14" height="14"/></svg>waits</span>
</div>"""


def legend() -> str:
    pts = wavy([(2 + i, 6) for i in range(0, 41)], amp=3.6)
    return LEGEND.replace("@WAVE@", poly_d(pts))


def page(wf: dict, report: dict, src_ok: bool | None, wf_path: Path) -> str:
    pos = layout(wf)
    diagram, W, H = svg(wf, pos, report)
    nlabel = {n["id"]: n["label"] for n in wf["nodes"]}
    ok = report["outboundNeedsPerson"]
    irr = [nlabel[i] for i in report["irreversibleNodes"]]
    if ok:
        verdict = (f'<div class="verdict pass"><b><span class="tag">PASS</span>Outbound needs a person\'s OK</b>'
                   f'<p>Every irreversible step ({esc("; ".join(irr)) or "none"}) is reached only through a human-decided edge '
                   f'since the last model-decided edge.</p></div>')
    else:
        items = ""
        for v in report["violations"]:
            chain = " ← ".join([f"<b>{esc(nlabel[v['node']])}</b>"] +
                               [f"{esc(p['decider'])} edge from “{esc(nlabel[p['from']])}”" for p in v["path"]])
            items += f"<p>{chain}. No human-decided edge sits between the last model decision and the irreversible step.</p>"
        verdict = (f'<div class="verdict fail"><b><span class="tag">FAIL</span>Outbound needs a person\'s OK</b>{items}</div>')
    badset = {(p["from"], p["to"]) for v in report["violations"] for p in v["path"]}
    rows = ""
    for e in wf["edges"]:
        d = e["decider"]
        note = f"<br><span class='el'>{esc(e['note'])}</span>" if e.get("note") else ""
        rows += (f'<tr class="{"bad" if (e["from"], e["to"]) in badset else ""}">'
                 f'<td><span class="chip c-{d}">{d}</span></td><td>{esc(nlabel[e["from"]])} → {esc(nlabel[e["to"]])}</td>'
                 f'<td>{esc(e["label"])}{note}</td><td><code>{esc(e["source"])}</code></td></tr>')
    nrows = ""
    for n in wf["nodes"]:
        eff = n["effect"] + (f" {n['hours']} h" if n["effect"] == "trust" else "")
        note = f"<br><span class='el'>{esc(n['note'])}</span>" if n.get("note") else ""
        nrows += (f'<tr><td><span class="chip">{esc(eff)}</span></td><td>{esc(n["label"])}{note}</td>'
                  f'<td><code>{esc(n["source"])}</code></td></tr>')
    srcline = {True: "Every citation was checked against the files and symbols named.",
               None: "Citations were not machine-checked in this render.",
               False: ""}[src_ok]
    desc = f'<p class="sub">{esc(wf["description"])}</p>' if wf.get("description") else ""
    return f"""<!doctype html>
<html lang="en-GB"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1,viewport-fit=cover">
<title>{esc(wf['title'])}</title><style>{CSS}</style></head><body><main>
<h1>{esc(wf['title'])}</h1>{desc}
{verdict}
{legend()}
<div class="scroll">{diagram}</div>
<p class="hint">Time runs left to right. On a phone, swipe the diagram sideways; the tables below carry the same facts as text.</p>
<h2>Who decides each step</h2>
<div class="tbl"><table><thead><tr><th>Decider</th><th>Step</th><th>What happens</th><th>Where in the code</th></tr></thead><tbody>{rows}</tbody></table></div>
<h2>What each node does to the world</h2>
<div class="tbl"><table><thead><tr><th>Effect</th><th>Node</th><th>Where in the code</th></tr></thead><tbody>{nrows}</tbody></table></div>
<p class="foot">Read from the code on {esc(wf.get('sourceAsOf', 'an unrecorded date'))}. {srcline}
Verdict: <code>DAGlib.Workflow.Feynman.OutboundNeedsPerson</code> via <code>feynman-check</code> (schema {esc(str(report.get('schemaVersion')))}); source <code>{esc(wf_path.name)}</code>.</p>
</main></body></html>"""


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("workflow", type=Path)
    ap.add_argument("-o", "--out", type=Path)
    ap.add_argument("--root", type=Path, default=REPO_ROOT, help="checkout the citations are relative to")
    ap.add_argument("--no-verify-sources", action="store_true")
    a = ap.parse_args(argv)
    wf = json.loads(a.workflow.read_text())
    report = run_check(a.workflow)
    src_ok = None
    if not a.no_verify_sources:
        bad = verify_sources(wf, a.root)
        if bad:
            print("citation check FAILED:\n - " + "\n - ".join(bad), file=sys.stderr)
            return 2
        src_ok = True
    out = a.out or a.workflow.with_suffix(".html")
    out.write_text(page(wf, report, src_ok, a.workflow))
    print(json.dumps({"out": str(out), "outboundNeedsPerson": report["outboundNeedsPerson"],
                      "violations": len(report["violations"]), "sourcesChecked": src_ok is True}))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
