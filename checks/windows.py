#!/usr/bin/env python3
"""Exhaustive small-word tests and exact rounding examples. Python 3.10+."""
from itertools import product, combinations


def insist(ok):
    if not ok:
        raise AssertionError("incorrect finite identity")


def copied(b, steps):
    r = 0
    for d in steps:
        if d <= r or not b[d] or b[d+1:d+r+1] != b[1:r+1]:
            return False
        r += d
    return True


words = copies = 0
caught = [False]*3
for n in range(7, 14):
    shapes = [(a, b, n-a-b) for a in range(1, n)
              for b in range(a+1, n) if n-a-b > a+b]
    for body in product((0, 1), repeat=n):
        bits = (1,) + body
        pts = [i+10 for i, t in enumerate(bits) if t]
        for m in range(2, len(pts)+1):
            values = [sum(pts[i:i+m]) for i in range(len(pts)+1-m)]
            insist(all(x < y for x, y in zip(values, values[1:])))
        words += 1
        for d in shapes:
            if not copied(bits, d):
                continue
            copies += 1
            u = [sum(t for t in pts if 10 < t <= 10+k) for k in d]
            w = [sum(bits[1:k+1]) for k in d]
            for mask in range(1, 8):
                selected = [i for i in range(3) if (mask >> i) & 1]
                end = 10 + sum(d[i] for i in selected)
                insist(end in pts)
                actual = sum(t for t in pts if 10 < t <= end)
                first = sum(u[i] for i in selected)
                edges = list(combinations(selected, 2))
                insist(actual == first + sum(w[i]*d[j] for i, j in edges))
                insist(pts.index(end) == sum(w[i] for i in selected))
                caught[0] |= actual != first
                caught[1] |= actual != first + sum(w[j]*d[i] for i, j in edges)
                caught[2] |= actual != first + sum(d[j] for i, j in edges)
insist(copies > 0 and all(caught))
print("Words:", words, "marked cubes:", copies, "mutations caught:", sum(caught))


def diff(u):
    return sum((-1)**i.bit_count()*a for i, a in enumerate(u))


# Quadratics on three bits after a common denominator of 97.
faces = 0
for offsets in product((-3, -1, 0, 1, 3), repeat=6):
    vals = [0]*8
    for k, s in enumerate((1, 2, 4, 3, 5, 6)):
        for v in range(8):
            if s & v == s:
                vals[v] += 97*(k-2) + offsets[k]
    near = [(2*v+97)//194 for v in vals]
    if max(8*abs(97*a-b) for a, b in zip(near, vals)) >= 97:
        continue
    insist(diff(vals) == diff(near) == 0)
    faces += 1
    near[7] += 1
    insist(diff(near) != 0)
insist(faces > 0)
print("Rounded faces checked and altered vertices detected:", faces)
