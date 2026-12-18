"""Small checks for the shorter hand proof in Section 5.

No packages or external inputs. Masks are binary, constant coefficient
first. The Lean route checks all fourteen excluded hyperplanes directly.
"""
from itertools import product


def require(p):
    if not p:
        raise ValueError("failed a four-by-eight check")


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def dot(a, b):
    return (a & b).bit_count() % 2


def change(f):
    # Pull back a functional by t -> 1+t on cubics.
    return sum(dot(f, x) << i for i, x in enumerate((1, 3, 5, 15)))


def reverse(f):
    return int(f"{f:04b}"[::-1], 2)


def orbit(f):
    found = {f}
    while True:
        nxt = {g(x) for g in (reverse, change) for x in found}
        if nxt <= found:
            return found
        found.update(nxt)


def preimages(d):
    return {x: {mul(x, y): y for y in range(256)} for x in d}


def images(d):
    return set.intersection(*(set(m) for m in preimages(d).values()))


def blocked():
    seen = {6}
    require(orbit(6) == seen)
    for f, d in ((1, (4, 6, 12, 14)), (2, (1, 5, 9, 13)),
                 (7, (8, 11, 13, 14)), (11, (3, 7, 9, 13))):
        require(not (seen & orbit(f)))
        seen.update(orbit(f))
        a, b, c, e = d
        require(len(set(d)) == 4 and 0 not in d and not (a ^ b ^ c ^ e))
        require(all(dot(x, f) == 0 for x in d))
        w = images(d)
        if f == 1:
            require(mul(a, b) ^ mul(a, c) ^ mul(b, c) == 0)
        elif f in (2, 7):
            require(w == ({0, 175} if f == 2 else {0}))
        else:
            div = preimages(d)
            require(w == {mul(mul(c, e), p) for p in range(8)})
            for p in range(8):
                q = mul(e, p)
                z = mul(c, q)
                require((div[c][z], div[b][z], div[a][z]) == (q, mul(3, q), mul(7, q)))
            # For each plane P in P_3, P meets tP + t^2 P.
            planes = {frozenset((0, i, j, i ^ j))
                      for i, j in product(range(1, 8), repeat=2) if i != j}
            require(len(planes) == 7)
            for plane in planes:
                kill = {(p << 1) ^ (q << 2) for p, q in product(plane, repeat=2)}
                require(len(plane & kill) > 1)
        print("orbit", sorted(orbit(f)), "inputs", d, "common outputs incl zero", len(w))
    require(seen == set(range(1, 16)))


def active(x):
    return {i for i in range(16) if dot(x, i or 6)}


def residual():
    require([x for x in range(1, 16) if len(active(x)) == 8] == [1, 6, 7, 8, 9, 14, 15])
    d = (1, 6, 8, 15)
    require(set.intersection(*(active(x) for x in d)) == {11, 13})
    require(images(d) == {0, 120, 136, 240})
    div = preimages(d)
    require({div[6][w] for w in images(d)} == {0, 20, 40, 60})
    for x, omit, left in [(3, 8, {0, 1, 2, 5, 6}), (12, 1, {0, 4, 6, 8, 10}),
                          (2, 8, {0, 2, 3, 6, 7}), (4, 1, {0, 4, 6, 12, 14})]:
        require(active(x) - active(omit) == left)
    for y, pivot in [(20, 1), (40, 2)]:
        a, b = mul(3, y), mul(12, y)
        require(not (a & 2 or b & 512))
        require((a >> 2 & 1) + 2 * (b >> 8 & 1) == pivot)
    left = active(2) - (active(15) - {13}) - {0, 3, 6, 12}
    require(left == {10, 15} and left <= active(7))
    require({div[15][w] for w in images(d)} == {0, 8, 16, 24})
    for z in (8, 16, 24):
        require(not (mul(2, z) & 6 or mul(4, z) & 768))
        require(mul(2, z) not in images((7,)))
    print("residual pivot and final three divisibility checks passed")


if __name__ == "__main__":
    blocked()
    residual()
