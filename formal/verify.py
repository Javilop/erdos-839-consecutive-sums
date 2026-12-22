#!/usr/bin/env python3
"""Check axiom sets and altered public signatures after building the Lean package."""
from pathlib import Path
import re
import subprocess as sp
import tempfile

names = set('''Audit.merge
Audit.cross_difference
Audit.upper_digit
Audit.pair_surplus
Audit.phase_cell
Audit.rounded_relation
Audit.force_value
Audit.strict_blocks'''.split())
standard = {"propext", "Classical.choice", "Quot.sound"}
source = Path("Audit.lean").read_text(encoding="utf-8")


def run(path):
    return sp.run(["lean", "-j1", "-s65536", "-DwarningAsError=true", str(path)],
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)


result = run("Audit.lean")
print(result.stdout, end="")
if result.returncode:
    raise SystemExit("positive control failed")
rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
if len(rows) != len(names) or {n for n, _ in rows} != names:
    raise SystemExit("incomplete axiom reports")
if any(not set(s.split(", ")) <= standard for n, s in rows):
    raise SystemExit("unexpected axioms")
for label, old, new in [
    ('translate', 'xs.sum + xs.length * d', 'xs.sum + d'),
    ('second', 'A = h * w', 'A = h + w'),
    ('third', 'H + t*m', 'H + m'),
    ('pair', ': δ*n/2 ≤ pairs', ': δ*n ≤ pairs'),
    ('phase', '|k - θ| ≤', '|k + θ| ≤'),
    ('round', ': k = 0', ': k = 1'),
    ('value', 'y = x + Δ', 'y = x + Δ + 1'),
    ('blocks', ': xs.sum < ys.sum', ': ys.sum < xs.sum'),
]:
    if source.count(old) != 1:
        raise SystemExit(f"ambiguous mutation for {label}")
    with tempfile.TemporaryDirectory(dir=".") as d:
        path = Path(d, "Control.lean")
        path.write_text(source.replace(old, new), encoding="utf-8")
        bad = run(path)
        message = bad.stdout.lower()
        if bad.returncode != 1 or "type mismatch" not in message or "unknown" in message:
            print(bad.stdout)
            raise SystemExit(f"unexpected result for {label}")
        print(f"Rejected altered interface: {label}")
