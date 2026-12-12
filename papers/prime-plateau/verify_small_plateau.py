"""Exact small examples for the prime plateau manuscript (Python 3.10+)."""
from functools import lru_cache

def progressions(p, n):
    return [sum(1 << (a+i*d-1) for i in range(p))
            for d in range(1, (n-1)//(p-1)+1)
            for a in range(1, n-(p-1)*d+1)]

def vertices(e):
    while e:
        bit = e & -e
        e ^= bit
        yield bit

def find_holes(p, n, budget):
    edges = progressions(p, n)
    @lru_cache(None)
    def visit(holes):
        remaining = budget-holes.bit_count()
        uncovered = [e for e in edges if not e & holes]
        if not uncovered:
            return holes
        if remaining <= 0:
            return None
        # A disjoint family of uncovered progressions costs one hole per edge.
        union = count = 0
        for e in uncovered:
            if not e & union:
                union |= e
                count += 1
                if count > remaining:
                    return None
        # Heuristic ordering only: every vertex of the selected edge is tried.
        weights = [0]*n
        for e in uncovered:
            for bit in vertices(e):
                weights[bit.bit_length()-1] += 1
        e = max(uncovered, key=lambda e: sum(weights[b.bit_length()-1]
                                            for b in vertices(e)))
        for bit in sorted(vertices(e), key=lambda b: weights[b.bit_length()-1],
                          reverse=True):
            result = visit(holes | bit)
            if result is not None:
                return result
        return None
    result = visit(0)
    calls = visit.cache_info().currsize
    return (None if result is None else
            [i+1 for i in range(n) if result >> i & 1]), calls

if __name__ == "__main__":
    expected = {3: (3, [3,4,5,7]), 5: (4, [3,4,6,11,16,17,21]),
                7: (4, [7,14,21,28,30,32,35,38,43])}
    for p, (D, witness) in expected.items():
        w = p*(p-1)
        for j in range(1, D+1):
            H, calls = find_holes(p, w+j, p+j-2)
            print(p, j, H, calls)
            assert (H is not None) == (j == D)
        mask = sum(1 << (x-1) for x in witness)
        assert len(witness) <= p+D-2
        assert all(1 <= x <= w+D for x in witness)
        assert all(e & mask for e in progressions(p, w+D))
    print("All exact offsets and manuscript witnesses verified.")
