# Erdős problem 203 / JSP-000190 — periodic-cover screening

28 December 2026. Preliminary mathematical/computational investigation, not a solution to the original problem, not a priority claim.

The [original problem](https://www.erdosproblems.com/203) asks for a positive integer m coprime to 6 for which m·2^k·3^l+1 is composite for every pair of nonnegative integers k,l. The [Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/203.lean) and [JSP catalogue entry](https://github.com/TheJustinSunPrize/awards/blob/main/problems/catalog-0101-0200.md#JSP-000190) give the corresponding exact target. A finite certificate could consist of a periodic cover of the exponent lattice by suitable primes, with CRT selecting m. The [existing search](https://thsis.org/board/1297) examines periodic prime covers; the methods here are a preliminary pruning test. The underlying method uses standard group characters, CRT and the classical [Hunter spanning-tree union bound](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/abs/an-upper-bound-for-the-probability-of-a-union/092D711504BA968EF0D1D903A2685D60), not novel general probability theory. It is related to the exact cover and surplus accounting in our [#84](https://github.com/555tery/quandle-orbit-series/issues/84) research programme.

## The finite search space

For fixed L, consider primes 5 ≤ q ≤ 2,000,000 with 2^L = 3^L = 1 mod q. Let H_q = <2,3> in F_q^× and o_q=|H_q| dividing L. With a chosen generator z_q of H_q, write 2=z_q^a_q and 3=z_q^b_q in F_q^×. Selecting one allowed target c_q=z_q^t_q means selecting a fibre of the surjective homomorphism

    φ_q : (Z/L)^2 → Z/o_q, (k,l) ↦ a_q k + b_q l.

Each fibre covers exactly L²/o_q points. If m has no algebraic-factorization restriction, CRT can choose m≡−c_q^(-1) mod q simultaneously and choose m>q_max coprime to 6. Thus a full cover really implies a positive answer, using only the selected primes. Conversely a failure of this finite pool is not a negative answer to Erdős 203.

## Unavoidable overlaps

For two distinct primes q,r, their pair of characters is jointly surjective precisely when the lattice in Z² spanned by the columns (a_q,a_r), (b_q,b_r), (o_q,0), (0,o_r) has index one. This is equivalent to the gcd of the six 2×2 minors being one. For such a pair every two target fibres intersect in exactly L²/(o_q o_r) points, regardless of the choices of targets.

Put an edge between all jointly surjective pairs with this weight. For any forest T of these edges, order the vertices with parents before their children. Adding each child fibre necessarily overlaps its parent by the stated weight. The union size is at most

    Σ_q L²/o_q − Σ_{(q,r)∈T} L²/(o_q o_r).

Using a maximum-weight spanning forest gives the following exact bounds in this finite pool (numerators count grid points, not rounded estimates).

| L | primes | sum of individual sizes | forced forest overlap | union cap | cap / L² |
|---:|---:|---:|---:|---:|---:|
| 2520 | 23 | 5823720 | 986622 | 4837098/6350400 | 0.761699735 |
| 5040 | 31 | 25945920 | 4547088 | 21398832/25401600 | 0.842420635 |
| 10080 | 33 | 104852160 | 18454632 | 86397528/101606400 | 0.850315807 |
| 15120 | 41 | 239379840 | 42262920 | 197116920/228614400 | 0.862224427 |
| 30240 | 45 | 967498560 | 171538920 | 795959640/914457600 | 0.870417218 |

All five rows exclude a full pure periodic prime cover within this specific pool, including periods for which the ordinary mass bound is larger than one. The same limit applies if a subset of these primes is used, because allowing every extra prime cannot decrease the best possible cover. The result says nothing about primes outside the cutoff, nonperiodic constructions or other compositeness mechanisms.

## Odd-power hybrid screen

If m=A^D for odd D, then cells for which some prime d divides D,k,l are automatically composite by the factorization of X^d+1, apart from irrelevant small A which can be excluded. However the target c_q must lie in the D-th powers of F_q^× (the minus sign is harmless since D is odd). Put h_q=(q-1)/o_q, G=gcd(D,q-1), u=G/gcd(G,h_q), d=gcd(D,o_q). This restricts the exponent of c_q to multiples of u. In the stratum k≡r,l≡s mod D, an allowed target can cover at most d/o_q of the stratum if gcd(u,d) divides a_q r+b_q s, and zero otherwise. Therefore for every unfactorized stratum a necessary condition is that the sum of those individual maxima is at least one. We assume D divides L.

For L=30240, the smallest such summed mass across the unfactorized strata is 21834/30240 for D=3; 25020/30240 for D=5; 15030/30240 for D=15; 17514/30240 for D=21; and 22225/30240 for D=35. Each is less than one, so those five restricted odd-power ansatzes fail on the same finite prime pool even before accounting for overlap. For D=3,5,15 these bounds also exclude the tested smaller periods divisible by D. Other factorization templates and larger or fundamentally different prime pools remain open.

## Next step

Avoid expending exact synthesis search on a candidate pool already excluded by these bounds. Scan new periods, enforce the power-residue constraints, then use a CRT-digit CEGIS oracle: choose target character fibres, obtain an uncovered exponent vector by exact constraint solving, add its cover constraint, and iterate. A full covering of the torus is a finite witness; a negative finite test is only an exclusion for the tested pool.

The tests used modular exponentiation and exact integer arithmetic for the grid counts (prime sieve through 2,000,000, multiplicative-order reduction and Kruskal forest). Reproduction in Python 3 (independent rerun recommended):

```python
from math import gcd, isqrt

N = 2_000_000
prime = bytearray(b"\x01") * (N + 1)
prime[:2] = b"\x00\x00"
for p in range(2, isqrt(N) + 1):
    if prime[p]:
        prime[p*p::p] = b"\x00" * ((N - p*p)//p + 1)

def factors(n):
    ans = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            ans.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        ans.append(n)
    return ans

def pool(L):
    out = []
    for q in range(5, N+1):
        if not prime[q] or pow(2,L,q) != 1 or pow(3,L,q) != 1:
            continue
        o = gcd(L,q-1)
        for p in factors(o):
            while o % p == 0 and pow(2,o//p,q) == pow(3,o//p,q) == 1:
                o //= p
        g = next(g for g in range(2,q) if all(pow(g,(q-1)//p,q) != 1 for p in factors(q-1)))
        g = pow(g,(q-1)//o,q)
        logs = {}
        z = 1
        for j in range(o):
            if z in (2,3):
                logs[z] = j
            z = z*g % q
        out.append((q,o,logs[2],logs[3]))
    return out

def forest(L, Q):
    es = []
    for i,(_,o,a,b) in enumerate(Q):
        for j,(_,v,c,d) in enumerate(Q[:i]):
            if gcd(o*v,o*c,o*d,v*a,v*b,a*d-b*c) == 1:
                es.append((o*v,j,i))
    parent = list(range(len(Q)))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    w = 0
    for den,i,j in sorted(es):
        x,y = root(i),root(j)
        if x != y:
            parent[x] = y
            w += L*L//den
    return w

def min_hybrid_mass(L,Q,D):
    assert L % D == 0 and D % 2 == 1
    fs = factors(D)
    records = []
    for r in range(D):
        for s in range(D):
            if any(r % p == s % p == 0 for p in fs):
                continue
            m = 0
            for q,o,a,b in Q:
                G = gcd(D,q-1)
                u = G//gcd((q-1)//o,G)
                d = gcd(D,o)
                if (a*r+b*s) % gcd(u,d) == 0:
                    m += L*d//o
            records.append((m,r,s))
    return min(records)

for L in [2520,5040,10080,15120,30240]:
    Q = pool(L)
    raw = sum(L*L//o for _,o,_,_ in Q)
    loss = forest(L,Q)
    print(L,len(Q),raw,loss,raw-loss,L*L)
    for D in [3,5,15,21,35]:
        print("hybrid", D, min_hybrid_mass(L,Q,D), "/", L)
```


## Independent computational extension (same bounded prime pool)

A separate implementation reproduced the five forest caps and extended the period scan. Rounded upper bounds: L=55440: 0.950282; 110880: 0.961255; 332640: 0.983462; 720720: 1.017072; 1441440: 1.028787; 2162160: 1.039493; 4324320: 1.051605; 8648640: 1.056253. These figures do not imply existence of a cover for any period with cap above one. The odd-power D=5 stratum-wise overlap screen also fails for the larger tested periods through 8648640. The independent reproduction was computational, not external human peer review.
