# Principal-result novelty audit — pass 1 (2026-12-11)

[Main results index](RESULTS_INDEX.md). Selected 14 rows by breadth and importance, plus concrete prior-art leads and one computational record. This is a targeted first pass, not an exhaustive literature review, proof verification, or certification of originality. Source dates are compared with dated repository records when available. External full text could not be retrieved for Jespers et al., Ercan–Güloğlu or the 1981 metabelian paper; those reviews are explicitly limited. A/B only for complete implications, C for unresolved compound claims, E for computational evidence. Later stronger results do not retroactively erase an earlier dated contribution.

## Per-result findings

### Q-01 — C

**Comparison source:** [BCNW, arXiv:2004.10227v3 (18 Aug 2020), p.13, Lemma 5.5, Cor.5.6, Question 5.7 and Examples 4.1–4.2](https://arxiv.org/pdf/2004.10227).

The source establishes the tOS extension result and asks OS/OS_ω closure. The negative uniform-depth example is a direct recombination of its dihedral and disjoint-union constructions, as the 24 Nov 2026 resolution already credits. Neither the full pointwise OS inequality nor sharpness for every pair follows from Lemma 5.5 (the terminal blocks need not be singletons). Retain C for the full compound row; no originality claim for the negative example.

### Q-02 — C

**Comparison source:** [BCNW v3 (2020), p.17, Prop.5.23, Cor.5.24 and Question 5.25; 0thernes research archive, 3 Dec 2026 report](https://arxiv.org/pdf/2004.10227).

BCNW asks the two bounds and proves a bound for full conjugation quandles only. The repository records explicit negative answers by 26 Nov, with attribution clarified 2 Dec. The later 3 Dec archive reports the second part by unitriangular conjugation subquandles (https://github.com/0thernes/0thernes-research-archive); it is not earlier art relative to the dated repository comment. Classical group constructions remain credited. No earlier explicit answer located in this search; not proof of priority.

### Q-10 — C

**Comparison source:** [BCNW v3, Prop.5.23 and Question 5.25 (2020); repository 26 Nov 2026](https://arxiv.org/pdf/2004.10227).

The cited 2-Engel criteria and inclusion bounds do not give the 3×3 square-zero-polynomial family with exact Pell recurrence and orbit cardinalities. Known group machinery is not a full implication. Keep C; a targeted search of NTT and related Engel constructions with exact filtration still needed.

### Q-04 — C

**Comparison source:** [Jespers, Letourmy, Properzi, Trombetti, Van Antwerpen, Free Skew Braces and Free Solutions of the Yang–Baxter Equation, arXiv:2606.27056, 25 Jun 2026 (abstract inspected); Ishikawa, Knot quandles vs. knot biquandles (2020)](https://arxiv.org/abs/2606.27056).

The June paper already establishes free structure skew braces for free nondegenerate bijective solutions, and word-problem results in right-nilpotent classes. Neither its abstract nor Ishikawa's classical/surface-link result establishes the explicit unrestricted strong-biquandle permutation table and word-problem theorem. Strong switch/diagonal conditions must be compared before transferring. Keep C; full June manuscript was inaccessible in this pass.

### Q-39 — C

**Comparison source:** [Jespers et al., arXiv:2606.27056 (25 Jun 2026), abstract](https://arxiv.org/abs/2606.27056).

Explicit earlier overlap: free structure skew brace of a free nondegenerate bijective YBE solution. Do not claim that generic universal-property assertion as new. The full row also asserts injectivity for the particular strong-biquandle model and a Rota–Baxter word-problem route, not established from the inspected abstract; retain C pending category comparison and full-text audit.

### Q-21 — C

**Comparison source:** [Jespers et al., arXiv:2606.27056 (25 Jun 2026), abstract; Bardakov–Singh–Singh, Free quandles and knot quandles are residually finite (2019)](https://arxiv.org/abs/2606.27056).

Earlier residual finiteness/Hopfian and identity detection concern right-nilpotent free objects under additional conditions; free-quandle residual finiteness does not automatically transfer to strong biquandles/skew braces. The unrestricted claim is not covered by these sources, but the repository finite-separation proof needs independent review. Full June paper inaccessible; no promotion in proof status.

### G-12 — C

**Comparison source:** [Ercan–Güloğlu, arXiv:2609.06994v1 (7 Sep 2026), abstract; Bachiller–Cedó–Jespers–Okniński arXiv:1705.08493, Example 2.7 (credited in 24 Nov repository comment)](https://arxiv.org/abs/2609.06994).

The original paper studies the ideality question and gives sufficient conditions, not a counterexample in its inspected abstract. Repository explicitly modifies the known order-24 simple brace example via a modular sign action on F₂²; the old seed is not novel. No full implication for the order-96 counterexample or general residual formula found. Original September full text inaccessible; no priority certification.

### C-214 — C

**Comparison source:** [Barmak, Invariants for metabelian groups of prime power exponent, colorings and stairs, arXiv:2003.04392 (2020); Canadian J. Math. 75 (2023); Newman (1984); On 2-generator metabelian groups of prime-power exponent (1981 bibliography hit)](https://arxiv.org/abs/2003.04392).

Barmak's abstract explicitly describes improvements to bounds on M(2,2^k), and credits Newman. These sources identify close prior art but do not establish the entire prime-power exact order and integral layer formula from the inspected material. The 1981 full text was inaccessible, so the exact formula's priority is particularly unresolved. Retain C and prioritize retrieval of the older paper and full Barmak comparison.

### C-96 — C

**Comparison source:** [Elsholtz–Hunter–Proske–Sauermann, arXiv:2406.12290 (2024), Thm 1.1; Tao optimization-problems constant 4c page, references and chronology checked; Elsholtz–Roth, arXiv:2611.40206 (30 Nov 2026)](https://teorth.github.io/optimizationproblems/constants/4c.html).

The 2024 area 7/24 yields 2sqrt(log₂(24/7)); our 73/250 is strictly larger (1752>1750), hence the 27 Nov bound is a strict numerical improvement over that source. The public catalog separately attributes the 27 Nov theorem to this repository, with verification caveats. Elsholtz–Roth's stronger bound was posted 30 Nov; it supersedes numerical strength, not historical priority. Keep C. No Lean replay or assertion that all earlier constructions have been exhausted.

### U-20261211-23 — E

**Comparison source:** [Tao constant 4c catalog, latest listed Kawane bound 2.5856858564, 10 Dec 2026, and Elsholtz–Roth (30 Nov)](https://teorth.github.io/optimizationproblems/constants/4c.html).

The reported 2.5053671906 is strictly smaller than the catalog's listed upper bounds. The catalog does not yet list this specific witness; it is not an acceptance or independent proof of the analytic transfer. Keep E and distinguish numerical comparison from validity and priority.

### U-20261211-33 — C

**Comparison source:** [Li–Nasybullov–Yan arXiv:2612.03141v1 (2 Dec 2026), Thm 4, Conj 1; aiXiv:2612.03126 (8 Dec 2026), problem-page summary](https://arxiv.org/html/2612.03141v1).

LNY recognition theorem has height ≤2. The 8 Dec independent report covers order ≤15 and a divisibility-defined branch family (https://aixiv.online/problems/li-nasybullov-yan-conjecture-on-orbit-series-tree-recognition). Neither establishes arbitrary-height nonrecognition for every tree admitting a medial realization; the repository comment dates 7 Dec. Retain C; overlap of particular trees is not full subsumption.

### U-20261211-40 — C

**Comparison source:** [Li–Nasybullov–Yan arXiv:2612.03141v1 (2 Dec), Thm 4, Conj 1; aiXiv:2612.03126 (8 Dec)](https://arxiv.org/html/2612.03141v1).

The 10 Dec torus-range class condition h₀≥c does not follow from the height≤2 result or finite order≤15 coverage. Lazard correspondence is classical; no source covering the full nonrecognition conclusion under the multiplicity-sensitive class condition was identified. Keep C; separate proof and priority audits remain.

### U-20261211-46 — B

**Comparison source:** [Schrijver, Combinatorial Optimization (2003), Ch.44, greedy polymatroid theorem and Thm 44.6 (McDiarmid 1975c), p.781](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-44%3ASubmod%2BPolymat.pdf).

For each cover the allowed retained sets are bases of a rank-m truncation of the direct sum of free matroids on path edges and U_{ℓ−1,ℓ} on cycles; the rank of the union of orbit classes S is min(m,v_F(S)−z_F(S)). Projection to class sums gives that rank base polytope by the greedy theorem (all linear objectives constant on classes). Weighted sums of rank polytopes equal the sum-rank polytope by Thm 44.6 and scaling; taking the top-rank face gives exactly B(Eρ_F). Feasibility of m u is the defining rank system. Entire indexed statement follows by standard constructions and these earlier theorems; move to B, preserve the application.

### U-20261211-47 — B

**Comparison source:** [Schrijver, Combinatorial Optimization (2003), Ch.44, §44.6d, pp.779–780, eq. (44.65)](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-44%3ASubmod%2BPolymat.pdf).

For nonnegative b with total m, the maximum z(I) over z∈P(ρ), z≤b equals min_S[ρ(S)+b(I∖S)] by (44.65). Every feasible z extends coordinatewise to a base y (p.779), so max_{y∈B}Σ_i min(y_i,b_i) equals that maximum (reverse direction: y∧b is feasible). As both totals equal m, half-L1 distance is m−Σ_i min(y_i,b_i), hence max_S[b(S)−ρ(S)]. This applies without extra hypotheses to the exact opening imbalance. Full implication; move to B.

## Outcome

Two C→B transfers, eleven C retained, one E retained. No newly established priority or proof status. Next: full-text comparison of the free-skew-brace and metabelian literature; focused audits of G-01, G-35, G-83, Q-05, Q-18, B-series, C-09 and C-268.
