"""Small-case checks for the Pell and NTT orbit formulas.

Construct the initial conjugacy class by actual conjugation with
matrix generators, then compute each principal term by orbit traversal.
Compare the full sets (Pell) or cardinalities (NTT) to the formulas.
Requires NumPy. Run: python check_orbits.py
"""
from collections import deque
from itertools import product
import numpy as np


def audit(n, truncated=False):
    mon = [i for i in range(1 << n) if not truncated or i.bit_count() <= 1]
    idx = {v: i for i, v in enumerate(mon)}
    d = len(mon)
    N = 1 << d
    bm = np.zeros((N, N), dtype=np.uint16)
    for i, a in enumerate(mon):
        for j, b in enumerate(mon):
            if not (a & b) and (a | b) in idx:
                x = ((np.arange(N) >> i) & 1).astype(np.uint16)
                y = ((np.arange(N) >> j) & 1).astype(np.uint16)
                bm ^= (x[:, None] * y[None, :]) << idx[a | b]
    I = np.eye(3, dtype=np.uint16)
    a = I.copy()
    a[0, 1] = 1

    def mul(A, B):
        C = np.zeros(np.broadcast_shapes(A.shape, B.shape), dtype=np.uint16)
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    C[..., i, j] ^= bm[A[..., i, k], B[..., k, j]]
        return C

    def coeff(k):
        allowed = [i for i, m in enumerate(mon) if m.bit_count() >= k]
        return [sum((1 << i) for i, t in zip(allowed, bits) if t)
                for bits in product([0, 1], repeat=len(allowed))]

    def param(b, c, e):
        p, q, s, t = np.array(list(product(coeff(c), coeff(b),
                                          coeff(b), coeff(e))),
                              dtype=np.uint16).T
        D = t ^ 1
        v = np.stack([bm[p, D] ^ bm[q, s], D, s], axis=1)
        u = np.stack([np.ones_like(p), p, q], axis=1)
        return I ^ bm[u[:, :, None], v[:, None, :]]

    def keys(A):
        return {x.tobytes() for x in A}

    def orbit(gens):
        # All supplied generators are involutions, so g^-1 = g.
        assert np.all(mul(gens, gens) == I)
        seen = {a.tobytes()}
        todo = deque([a])
        while todo:
            h = todo.popleft()
            for M in mul(mul(gens, h), gens):
                k = M.tobytes()
                if k not in seen:
                    seen.add(k)
                    todo.append(M.copy())
        return np.array([np.frombuffer(k, dtype=np.uint16).reshape(3, 3)
                         for k in sorted(seen)])

    if n <= 2 or truncated:
        # These generate I+M_3(J) by increasing-degree elimination.
        units = [a]
        for i in range(1, d):
            for j in range(3):
                for k in range(3):
                    g = I.copy()
                    g[j, k] ^= 1 << i
                    units.append(g)
        Q = orbit(np.array(units))
        assert keys(Q) == keys(param(1, 1, 1))
        assert np.all(mul(Q, Q) == I)
        ab = mul(a, Q)
        ab2 = mul(ab, ab)
        assert np.all(mul(ab2, ab2) == I)
        sizes = [len(Q)]
        b = c = e = 1
        while len(Q) > 1:
            Q = orbit(Q)
            b, c, e = b + c, c + 2*b, 2*b
            assert keys(Q) == keys(param(b, c, e))
            sizes.append(len(Q))
        print(n, truncated, "full", sizes, flush=True)

    if not truncated:
        Au = np.zeros((3, 3), dtype=np.uint16)
        Av = Au.copy()
        Aw = Au.copy()
        Au[0, 2] = Au[2, 1] = 1
        Av[0, 0] = Av[1, 1] = 1
        Aw[1, 2] = Aw[2, 0] = 1
        gens = np.array([a] + [I ^ ((1 << i) * M)
                              for i in range(1, d) for M in (Au, Av, Aw)])
        Q = orbit(gens)
        assert len(Q) == 1 << (d - 1)
        sizes = [len(Q)]
        r = 0
        while len(Q) > 1:
            Q = orbit(Q)
            r += 1
            assert len(Q) == 1 << sum(m.bit_count() >= 3**r for m in mon)
            sizes.append(len(Q))
        print(n, truncated, "NTT", sizes, flush=True)


if __name__ == "__main__":
    for n, t in [(1, False), (2, True), (2, False), (3, True), (3, False)]:
        audit(n, t)
