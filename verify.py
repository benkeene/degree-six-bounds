"""Exact standalone six-vertex check. Run with Python 3.10+."""

import json
import re
from pathlib import Path
from itertools import combinations, permutations


def check():
    data = json.loads(Path(__file__).with_name("certificate.json").read_text())
    scale, slope = data["scale"], data["slope"]
    if not __debug__:
        raise RuntimeError("Run without -O to enable data checks")
    assert type(scale) is int and type(slope) is int
    assert (scale, slope) == (10000, 24304)
    src = Path(__file__).with_name("DegreeSix") / "Local.lean"
    # Lean stores each row as 64 little-endian base-32 digits biased by 8.
    rows = []
    for weight, tag, packed in re.findall(
        r"⟨([0-9]+),([0-9]+),([0-9]+)⟩", src.read_text(encoding="utf-8")
    ):
        value = int(packed)
        assert value < 32**64
        entries = [((value >> (5 * j)) & 31) - 8 for j in range(64)]
        rows.append([int(weight), int(tag), entries])
    assert rows == data["squares"], "Lean and JSON certificate rows differ"
    # Coordinates 0..19 are the triples in lexicographic order.
    V = range(6)
    triples = list(combinations(V, 3))

    def mask(t):
        return 1 << triples.index(tuple(sorted(t)))

    moves = [[mask(p[i] for i in t) for t in triples] for p in permutations(V)]
    # Compute the symmetric score for both orders of the last pair.
    table = [[[0] * 64 for x in range(64)] for _ in range(5)]
    for w, r, v in data["squares"]:
        assert all(type(z) is int for z in (w, r, *v))
        assert w > 0 and r in (0, 2) and len(v) == 64
        for x in range(64):
            for y in range(64):
                table[r][x][y] += w * (30 * v[x] * v[y] + v[x] ** 2 + v[y] ** 2)
    bases = []
    for root in combinations(V, 4):
        a, b = sorted(set(V) - set(root))
        perms = {}
        for p in permutations(root):

            def links(x):
                return [mask((i, j, x)) for i, j in combinations(p, 2)]

            key = tuple(mask(set(root) - {i}) for i in p)
            perms[key] = links(a), links(b)
        bases.append(perms)

    def bits(m, L):
        return sum(1 << i for i, bit in enumerate(L) if m & bit)

    def score(m):
        defect = flags = 0
        for base in bases:
            r = sum(bool(m & t) for t in next(iter(base)))
            defect += max(0, r - 2)
            if r in (0, 2):
                for key, (a, b) in base.items():
                    if all(bool(m & t) == (i < r) for i, t in enumerate(key)):
                        flags += table[r][bits(m, a)][bits(m, b)]
        return 323 * scale * defect + slope * (408 - 57 * m.bit_count()) - flags

    visited = bytearray(1 << 20)
    worst, count = 10**15, 0
    for m in range(1 << 20):
        if visited[m]:
            continue
        val = score(m)
        if val <= 30 * scale:
            raise ValueError((m, val))
        worst = min(worst, val)
        count += 1
        ones = [j for j in range(20) if m >> j & 1]
        for move in moves:
            visited[sum(move[j] for j in ones)] = 1
    assert (count, sum(visited), worst) == (2136, 1 << 20, 318936)
    print(
        count,
        "orbits;",
        sum(visited),
        "labelled graphs; minimum score",
        worst,
        ">",
        30 * scale,
    )


if __name__ == "__main__":
    check()
