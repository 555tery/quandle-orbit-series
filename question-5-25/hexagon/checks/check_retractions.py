"""Independent small-case check of the iterated retraction formula.

Uses the complete conjugation operation tables over prime fields;
does not use upper central series or the formula to construct the tables.
Requires NumPy. Run: python check_retractions.py
"""
import itertools
import numpy as np


def table(p, m):
    n = m + 1
    pts = []
    for i in range(m):
        for vals in itertools.product(range(p), repeat=m - 1):
            u = np.zeros(n, dtype=np.int64)
            v = np.zeros(n, dtype=np.int64)
            u[:i], u[i], v[i + 1], v[i + 2:] = vals[:i], 1, 1, vals[i:]
            pts.append(np.outer(u, v))
    A = np.asarray(pts) % p
    lookup = {a.tobytes(): i for i, a in enumerate(A)}
    out = np.empty((len(A), len(A)), dtype=int)
    for i, N in enumerate(A):
        B = (A + N @ A - A @ N - N @ A @ N) % p
        out[i] = [lookup[b.tobytes()] for b in B]
    return out


def retract(T):
    _, first, classes = np.unique(T, axis=0, return_index=True, return_inverse=True)
    R = classes[T[np.ix_(first, first)]]
    assert np.array_equal(classes[T], R[classes[:, None], classes[None, :]])
    return R


def main():
    for p in (2, 3, 5):
        for m in range(2, 6 if p < 5 else 4):
            T = table(p, m)
            result = [len(T)]
            for r in range(m):
                T = retract(T)
                result.append(len(T))
            expected = [
                sum(p ** (min(h - 1, m - r - 1) + min(m - h, m - r - 1))
                    for h in range(1, m + 1))
                for r in range(m)
            ] + [1]
            assert result == expected, (p, m, result, expected)
            print(p, m, result)


if __name__ == "__main__":
    main()
