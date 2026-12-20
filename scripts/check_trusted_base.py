#!/usr/bin/env python3
"""Fail if any Lean source uses a construct that widens the trusted base.

Lean-aware: comments (`--`, nested `/- -/`) and string/char literals are blanked before
scanning, so the word `sorry` inside a docstring or a data string is not a violation, and a
real `sorry` after a dash elsewhere on the line is not hidden (the grep-based gate it
replaces had both bugs).

Forbidden tokens: sorry, admit, native_decide, `decide +native`, axiom, unsafe,
ofReduceBool, implemented_by, extern. Also `: Prop := True`, `:= trivial` on a theorem
whose statement is not `True`... only the unambiguous vacuous forms are scanned here;
semantic triviality is the kernel-level job of `check_faithfulness.py`.

usage: check_trusted_base.py [ROOT ...]   (default: .)   exit 0 clean, 1 violations
"""
from __future__ import annotations

import re
import sys
from pathlib import Path

FORBIDDEN = [
    (re.compile(r"(?<![\w.'])sorry(?![\w'])"), "sorry"),
    (re.compile(r"(?<![\w.'])admit(?![\w'])"), "admit"),
    (re.compile(r"(?<![\w.'])native_decide(?![\w'])"), "native_decide"),
    (re.compile(r"decide\s*\+\s*native"), "decide +native"),
    (re.compile(r"(?<![\w.'])axiom(?![\w'])"), "axiom"),
    (re.compile(r"(?<![\w.'])unsafe(?![\w'])"), "unsafe"),
    (re.compile(r"ofReduceBool"), "ofReduceBool"),
    (re.compile(r"implemented_by"), "implemented_by"),
    (re.compile(r"(?<![\w.'])extern(?![\w'])"), "extern"),
    (re.compile(r":\s*Prop\s*:=\s*True\b"), ": Prop := True"),
]


def blank(src: str) -> str:
    """Replace comments and string/char literals with spaces, keeping newlines."""
    out: list[str] = []
    i, n, depth = 0, len(src), 0
    while i < n:
        c = src[i]
        two = src[i : i + 2]
        if depth:
            if two == "/-":
                depth += 1; out.append("  "); i += 2
            elif two == "-/":
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif two == "/-":
            depth = 1; out.append("  "); i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
        elif c == '"':
            out.append(" "); i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    out.append("  "); i += 2
                else:
                    out.append("\n" if src[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
        elif c == "'" and re.match(r"'(\\.|[^\\'])'", src[i:]) and not (i and (src[i - 1].isalnum() or src[i - 1] in "_'")):
            m = re.match(r"'(\\.|[^\\'])'", src[i:])
            out.append(" " * len(m.group(0))); i += len(m.group(0))
        else:
            out.append(c); i += 1
    return "".join(out)


def scan(path: Path) -> list[str]:
    text = blank(path.read_text(encoding="utf-8", errors="replace"))
    hits = []
    for ln, line in enumerate(text.splitlines(), 1):
        for rx, name in FORBIDDEN:
            if rx.search(line):
                hits.append(f"{path}:{ln}: forbidden `{name}`")
    return hits


def main(argv: list[str]) -> int:
    roots = [Path(a) for a in argv] or [Path(".")]
    files = []
    for r in roots:
        files += [r] if r.is_file() else sorted(p for p in r.rglob("*.lean") if ".lake" not in p.parts)
    bad = [h for f in files for h in scan(f)]
    for h in bad:
        print(h)
    print(f"check_trusted_base: {len(files)} files, {len(bad)} violation(s)")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
