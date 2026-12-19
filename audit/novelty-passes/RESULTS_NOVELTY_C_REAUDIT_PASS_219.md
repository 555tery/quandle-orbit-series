# Category C re-audit — methodology review 219

17 December 2026 · [Current index](../../RESULTS_INDEX.md) · [Previous review](RESULTS_NOVELTY_C_REAUDIT_PASS_218.md) · Baseline 57ddc3c0a035ca278320585a5056cc0bb25cebac.

Five records reviewed; one transfer to E, four retained C. Original statements, proof links, chronology and evidence statuses preserved. Computational or auxiliary status is not a statement that a theorem is false, nor does the use of computation alone warrant E. No new S/A priority determination.

## C-170

**C → E.** [Log 76](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7234865443). The record provides auxiliary representation-search exclusions for the radius-three fifth-power approximation G3, not a resolution of the unrestricted Burnside problem. The finite permutation and projective-matrix exclusions are its main content; the single-cycle arbitrary-degree claim is also a finite exhaustive obstruction via support reduction. The uniform characteristic-five GL3 result is an elementary supporting calculation.

Fresh independent exact replay of the single-cycle case: fix a=(0 1 2 3 4). On its transitive orbit every nontrivial b-cycle must meet the support of a, and hence at most five b-cycles occur and the orbit has at most 25 points. Enumerate partitions of a subset of {0,1,2,3,4} into nonempty blocks (points outside the subset are b-fixed). For each block B of size r, place its minimum first in a 5-cycle; choose r−1 of the remaining four slots, permute the other r−1 elements of B over them, and assign fresh outside-support points to the other slots in increasing order. Sort blocks by minimum; all remaining choices of names for fresh points are equivalent under a permutation fixing the support of a. This enumerates all needed b up to relabeling, including b=1. The fresh JavaScript implementation composed permutations as (fg)(i)=f(g(i)), tested (ab)^5=(ab^−1)^5=1 for radius two, then (a²b)^5=(a²b^−1)^5=(ab²)^5=(a^−1b²)^5=1 for radius three. The group-theoretic reduction to six mixed tests is by cyclic conjugacy and inversion of all freely reduced words of length≤3.

| Orbit size | Configurations | Radius 2 | Radius 3 | Noncommuting radius 3 |
|---:|---:|---:|---:|---:|
|5|25|5|5|0|
|6|120|20|0|0|
|7|120|0|0|0|
|8|40|0|0|0|
|9|5|0|0|0|
|10|600|0|0|0|
|11|480|0|0|0|
|12|120|0|0|0|
|13|10|0|0|0|
|15|360|0|0|0|
|16|120|0|0|0|
|17|10|0|0|0|
|20|40|0|0|0|
|21|5|0|0|0|
|25|1|0|0|0|
|Total|2056|25|5|0|

All totals agree with the source. On other orbits a is identity, so the claimed commutation holds for arbitrary degree, even infinite. This is a new independent replay of one part, not of the source's full degree≤15 or PGL4(F3) enumerations. Those remain source-reported; no standalone verifier for those two searches was recovered in this pass.

Analytic GL3 proof reread: in characteristic five, A=I+X and B=I+Y with X³=Y³=0. The four traces of A^±1 B^±1 are 3 by the fifth-power hypotheses and inversion/cyclic conjugacy. Expand inverses to obtain tr(XY)=tr(X²Y)=tr(XY²)=tr(X²Y²)=0. If X has rank two, conjugate to E12+E23. The trace conditions give Y31=0, Y21+Y32=0 and (Y²)31=Y32 Y21=−Y21²=0; thus Y upper triangular and nilpotence forces its diagonal zero. The same applies if Y has rank two. Otherwise both have rank at most one; write their nonzero members as uφ and vψ. Their squares vanish, while tr(XY)=φ(v)ψ(u)=0 forces XY=0 or YX=0. All products of length three vanish, providing a common strict upper-triangular flag. This proves the supporting uniform claim over any characteristic-five field, not just F5. The generated group lies in UT3, a class-at-most-two group of exponent dividing five, so the two-generator normal form gives order at most 125. No priority claim or known earlier verbatim theorem for this small-matrix assertion. E is chosen because the record's principal purpose and content are auxiliary search exclusions and this direct trace/Jordan-form test; the exact scope and mathematical proof are not deleted.

## C-129

**C retained.** [Log 20](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227240714), [log 21](https://github.com/555tery/quandle-orbit-series/issues/79#issuecomment-7227314202). These prove two specified length-33 positive-word relations in unrestricted B(2,5) by automorphisms and fifth-power reductions, not only identities in the restricted finite quotient. The prior independent replay remains evidence; no new replay this pass. The original paper [Kuznetsov–Shlepkin, 2010](https://www.mathnet.ru/eng/timm554) explicitly gives candidate discrepancy relations, not proved inequalities.

New related full-text lead: A. A. Shlyopkin, *О подгруппах свободной двупорожденной бернсайдовской группы периода пять*, Vestnik SibGAU (2012), printed pp.70–75, [PDF](https://journals.eco-vector.com/2712-8970/article/viewFile/506131/127058). Extracted text and tables inspected; screenshot attempt redirected to HTML, so no successful visual table inspection claimed. Its tables select relations expressible in v=01,w=10, at even lengths 30,32,34,36. It proves a conditional sufficient criterion for a nonisomorphic two-generator subgroup if a listed relation holds, not the two length-33 identities. Its bibliography item 11 confirms Kuznetsov–Shlepkin, *О соотношениях в бернсайдовских группах B(2,5) и B₀(m,n)* (as printed in this bibliography), Mathematical Systems (2011), issue 9, pp.95–148; item 12 cites Arzumanyan's larger numbered relation array. A title/author search retrieved bibliographic traces but not the complete 2011 follow-up or array. No historical equivalence established. Retain C; the larger table might support a separate future comparison but is not evidence that the earlier certificates were known.

## U-20261212-03

**C retained.** [Shared matrix certificate](../../research/potentially-solved/bou-rabee-hooper-table-conjecture.md), [1(b)](../../research/potentially-solved/bou-rabee-hooper-question-1b.md), [1(c)](../../research/potentially-solved/bou-rabee-hooper-question-1c.md). Read the full shared argument. Its exact relations and infinitude witness were previously replayed (review 214); this pass does not duplicate that matrix calculation. The positive real spectrum of D and its conjugate E permits Hermite interpolation to express each as a polynomial of each positive power, so their noncommutation rules out virtual abelianness. Under z→z² the three-dimensional invariant subspace has a Hermitian Gram matrix with eigenvalues 1 and 1±sqrt(2)/|z²−1|, positive, and the invariant fixed line has a positive orthogonal complement decomposition. A virtually solvable unitary subgroup is virtually abelian by Lie–Kolchin applied to the connected Zariski closure of a finite-index solvable subgroup, then orthogonal splitting. Thus the claimed nonvirtual-solvability proof is not just an inference from infinitude. Integral matrix reduction gives residual finiteness. New searches retrieved the original [Bou-Rabee–Hooper paper metadata](https://arxiv.org/abs/1708.02093) and related Funar–Lochak *Profinite completions of Burnside-type quotients of surface groups* ([bibliographic DOI](https://doi.org/10.1007/s00220-018-3126-8)); the latter concerns surface-group quotients and related representations, not a verified exact implication for the extra commutator-power family. The Dlugie arXiv:2607.13316 retrieval again failed. No full theorem-level prior comparison of this exact image. Retain C.

## U-20261212-26

**C retained.** [General draft](../../research/potentially-solved/zelmanov-diagonal-rank.md), [dimension three](../../research/potentially-solved/zelmanov-dimension-three.md). Rechecked the dependency on -27: if 2^n−1>d², constant characteristic polynomial implies constant trace, and -27 already forces the full unitriangular conclusion. The only uncovered pairs in the displayed n≥max(3,d) region are n=d=3 and n=d=4. In dimension three the proof uses constant determinant one, equal trace of inverses, and the rank-two SL2 trace identity to reduce c to 0,1,3; the c=0 branch uses the known F2/P3 Heisenberg quotient and complete reducibility, and c=1 uses the fixed-line/fixed-covector pair argument. These are additional spectral-collapse steps. In the 4×4 boundary, the trace Gram rank forces c=d=4 or, for c≠d, a nonzero trace or the c=0 exceptional argument; the latter compares scalar squares of primitive images via common characteristic polynomial and projective commutation. More explicitly, for nonzero c the proper-factor argument and dimension-three induction in the existing draft force the primitive polynomial (t−1)^4. The zero-trace case needs the existing special proof. Hence no complete subsumption of -26 by -27; the shared range is not an independent contribution. The public Gelander 2024 bibliographic record was retrieved ([J. Algebra](https://doi.org/10.1016/j.jalgebra.2024.04.005)); the later Avni–Gelander arXiv:2609.27204 open attempt failed and exact-title search did not recover their cited companion. Earlier draft's detailed prior comparison remains the evidence; no new full-text inspection claimed.

## U-20261212-27

**C retained.** [Trace-only strengthening §6](../../research/potentially-solved/zelmanov-diagonal-rank.md#6-second-targeted-novelty-audit-and-a-trace-only-strengthening-12-december-2026). Reread the induction on d and the proof in §3. Known internal lemmas -24 (Gram rank) and -25 (proper-factor trivial composition factor when c≠0) give the trace-value reduction and proper-factor induction. They do not alone prove the cyclic-product case when n=d. In that case every length-d product of N_i=A_i−I omitting an index vanishes by proper-factor upper unitriangularity, and the primitive ordered product gives trace zero for every permutation product M. If M has a nonzero eigenvalue λ, the d suffix vectors built from its eigenvector give independent vectors on which each N_i acts only on its corresponding cyclic edge. M then has trace λ≠0, contradiction. Thus M is nilpotent, and any word of length d² is either zero via a repeated-index length-d block or is a periodic repetition M^d=0. This verifies the distinct final argument at the level of a source proof read, not independent formal certification. No matching earlier theorem established; the Avni–Gelander companion remains inaccessible as above. Retain C without treating the absence of a match as proof of novelty.

## Inventory

S 67, A 4, B 602, C 124, D 317, E 56 = 1170 numbered IDs; 22 unnumbered literature entries unchanged. Affected navigation counts recomputed. No new or retired IDs.
