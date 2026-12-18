"""Test every F4 upper construction in the range of Theorem 1.

A field element a+b*w is a+2*b as an integer, with w*w=w+1.
One multiplication per rational point, three per quadratic.
No input data or packages. The lower theorem is not tested by this code.
"""
from itertools import product

F = range(4)


def mul(x, y):
    z = x if y & 1 else 0
    return z ^ (0, 2, 3, 1)[x] if y & 2 else z


def require(p):
    if not p:
        raise ValueError("quadratic interpolation check failed")


def rank(rows):
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            x = row[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [mul(mul(x, x), y) for y in row]  # x^-1 = x^2
                break
            row = [a ^ mul(x, b) for a, b in zip(row, pivots[j])]
    return len(pivots)


def powers(a, b, s):
    """Remainders of 1,t,...,t^s modulo t^2+a*t+b."""
    u, v = [1], [0]
    for _ in range(s):
        u.append(mul(b, v[-1]))
        v.append(u[-2] ^ mul(a, v[-1]))
    return u, v


def test(m, n):
    s = m + n
    c = (s - 4 + 1) // 2
    quads = [(a, b) for a, b in product(F, repeat=2)
             if all(mul(x, x) ^ mul(a, x) ^ b for x in F)]
    require(len(quads) == 6 and c <= len(quads))
    rows, terms, lines = [], [], []

    def atom(u, v):
        terms.append([mul(u[i], v[j]) for i in range(m+1) for j in range(n+1)])
        return terms[-1]

    def target(row):
        rows.append(row)
        return [row[i+j] for i in range(m+1) for j in range(n+1)]

    for a in F:
        row = [1]
        for _ in range(s):
            row.append(mul(a, row[-1]))
        require(atom(row, row) == target(row))
    if s % 2 == 0:
        require(atom([0]*m+[1], [0]*n+[1]) == target([0]*s+[1]))

    for a, b in quads[:c]:
        u, v = powers(a, b, s)
        w = [x ^ y for x, y in zip(u, v)]
        p, q, r = atom(u, u), atom(v, v), atom(w, w)
        require([x ^ mul(b, y) for x, y in zip(p, q)] == target(u))
        require([z ^ x ^ y ^ mul(a, y) for x, y, z in zip(p, q, r)] == target(v))
        lines.append(len(terms)-3)

    require(rank(rows) == len(rows) == s+1)
    require(rank(terms) == len(terms) == s+1+c)

    def delta(z):
        return [z[(i+1)*(n+1)+j] ^ z[i*(n+1)+j+1] for i in range(m) for j in range(n)]

    differences = list(map(delta, terms))
    require(rank(differences) == c)
    for start in lines:
        group = differences[start:start+3]
        require(rank(group) == 1)
        require(all(rank([d[i:i+n] for i in range(0, m*n, n)]) == 2 for d in group))
    print(f"F4 {m+1} x {n+1}   outputs={s+1} products={len(terms)} shift dimension={c}")


if __name__ == "__main__":
    for s in range(6, 17):
        for m in range(3, s//2+1):
            test(m, s-m)
