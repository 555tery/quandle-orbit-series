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

## Pass 2 — operator series, representation kernels, and primary extremal results (2026-12-11)

24 additional numbered IDs inspected; 7 complete direct consequences transferred C→B and 17 retained in C. The first-pass decisions are retained. The selected rows were compared with earlier references and direct implications, not all papers were available in full. In particular the 2012 Isaacs–Meierfrankenfeld paper, the 2020 Ishikawa article, and the June 2026 free-skew-brace paper were not retrieved in full; those comparisons are explicitly limited. No new proof or Lean validation.

### G-02 — B (pass 2)

**Comparison source:** [Doerk–Hawkes, Finite Soluble Groups (1992), §A.14, definitions 14.5, 14.7, lemma 14.6, pp.48–49; §14.14](https://djvu.online/file/3RvEXLqPKtpdv).

The textbook explicitly uses iterated normal closures and gives T_i=H[G,{}_iH], together with containment in each term of an arbitrary subnormal chain. The proof uses only commutator identities, not finiteness: for X=D_iH, the normal closure of H is H[X,H]=H[D_i,H]. The stable term has a finite subnormal chain and is contained in every finite-defect subnormal overgroup by induction on its chain. Thus the entire stated identity/minimality is a direct established consequence, even for an arbitrary group when the tower stabilizes. The separate quantitative G-35 is NOT transferred; the trailing navigation reference in G-02 does not assert its proof.

### G-01 — C (pass 2)

**Comparison source:** [Isaacs–Meierfrankenfeld, Repeated and final commutators in group actions (2012), Proc. AMS 140, 3777–3783; Doerk–Hawkes (1992), §A.14](https://doi.org/10.1090/S0002-9939-2012-11228-6).

The inspected abstract of the 2012 paper covers finite group actions, normality of the final commutator under nilpotence and induced permutation groups. The textbook gives the closure tower identity, not this additive extension bound for arbitrary groups. Full text of the 2012 article was inaccessible here. Retain C; finite coprime-action identities do not by themselves imply the noncoprime bound.

### G-03 — C (pass 2)

**Comparison source:** [Isaacs–Meierfrankenfeld (2012), same article (abstract); Doerk–Hawkes, lemma 14.6](https://doi.org/10.1090/S0002-9939-2012-11228-6).

The endomorphism monoid and quotient-surjectivity absorption D_i=R_iD_j are broader than the inspected finite automorphism-action statements. The additive module analogue follows immediately from ideal powers, already acknowledged in #6. No earlier theorem covering the general nonabelian absorption was established. Full-text audit of the 2012 paper remains necessary.

### G-35 — C (pass 2)

**Comparison source:** [Doerk–Hawkes, Finite Soluble Groups (1992), §14.1, §14.6, §14.8 and §14.14; Isaacs–Meierfrankenfeld (2012), abstract](https://djvu.online/file/3RvEXLqPKtpdv).

Known: the canonical normal-closure chain and its comparison with subnormal chains, quotient and intersection properties, finite subnormal closure. These cover G-02, but concatenating chains only bounds actual subnormal defect when H is subnormal in the relevant groups. G-35 concerns stabilization at an arbitrary overgroup (possibly H not subnormal), and the inspected source does not give the quantitative sum or product identity for that setting. Retain C; no priority or independent proof certification.

### G-05 — C (pass 2)

**Comparison source:** [Gonçalves–Nasybullov, arXiv:1705.06842v1 (2017), p.9 Problem 2 and p.17 Example 2, eq. (11)](https://arxiv.org/pdf/1705.06842v1).

The problem is explicitly about the inner condition, with a strictly descending chain in the surrounding text. The authors' own affine construction supplies the mechanism used in our later rational triangular example, but their scalar construction does not give the retained rational E13 intersection along the strict 2-adic filtration. The separate residual-nilpotence correction G-19 is B. Keep C for the full explicit counterexample, already attributed as an adaptation; no full journal-version or priority audit.

### G-19 — B (pass 2)

**Comparison source:** [Gonçalves–Nasybullov, arXiv:1705.06842v1 (2017), p.17 Example 2 and eq. (11)](https://arxiv.org/pdf/1705.06842v1).

Let A be the additive translations F(T). The quotient by A is abelian, and for any nonidentity h in H the scalar h−1 is invertible in F(T), so [A,h]=A. Hence G'=A and every gamma_n for n≥2 equals A. This is a direct consequence of the source's own formula, contradicting the residual-nilpotence sentence in that preprint. The journal wording has NOT been verified. Reclassify B without claiming the correction was published earlier.

### G-10 — C (pass 2)

**Comparison source:** [Gonçalves–Nasybullov, arXiv:1705.06842v1, p.7 Corollary 1, Problem 1 and metabelian refinement (2017)](https://arxiv.org/pdf/1705.06842v1).

The original bound is n^(k−2)(n−1)/2 for k≥3 and a binomial metabelian refinement; neither gives the recorded extremal asymptotic in the specified regular-affine subclass or the unrestricted quadratic lower bound at weight four. Do not equate the restricted asymptotic with solution of the general sharp-width problem. No earlier matching lower bound found in this targeted search; correctness not independently audited.

### G-83 — C (pass 2)

**Comparison source:** [Gonçalves–Nasybullov, arXiv:1705.06842v1 (2017), p.7 Problem 1; repository 25 Nov 2026 construction](https://arxiv.org/pdf/1705.06842v1).

The original upper bounds do not imply a superlinear lower bound. The repository construction uses a truncated commutative polynomial layer and an alternating pairing hiding that layer in the operator derived algebra. Classical polynomial dimension counting is not by itself a prior theorem for flat-group verbal width. No earlier result covering the exact bound located. The full flatness verification and sharp global upper bound remain separate.

### G-33 — B (pass 2)

**Comparison source:** [O'Brien–Voll, Enumerating classes and characters of p-groups, arXiv:1203.3050v2 (5 Sep 2013), Theorem A, p.3, equations (3.1)–(3.3) and §4.2](https://arxiv.org/pdf/1203.3050v2).

The general class/character incidence theorem covers the class-two Lazard model. Directly, the conjugacy classes over v are cosets of im β(v,−) in W, giving the first sum. Count pairs (v,λ) with λβ(v,−)=0 either by v or λ to obtain the second. This holds also with unused central coordinates in W or radical in V. The rank/counting model is therefore established; later concrete code constructions and extremal prime-target results are not automatically subsumed. Move G-33 to B.

### G-42 — B (pass 2)

**Comparison source:** [Classical finite-group Fitting decomposition (see the cited 2018 IMN exposition, p.12, and #38 source)](https://www.oemg.ac.at/db/IMN/238).

For finite G, take stable kernel K and stable image H, G=K⋊H, φ|H an automorphism and φ|K nilpotent. On K the map k↦k⁻¹φ(k) is bijective: equality implies k₂k₁⁻¹ is fixed by φ, hence trivial. Writing g=kh gives Dφ=K·D(φ|H). H is a retract, and for any retraction r:G→H and α∈Aut(H), applying r to D(iαr) gives Dα. Thus the End condition on G is equivalent to the Aut condition for every retract. The other compact/character tests are separately indexed; the full finite equivalence is a direct consequence, not a new structural classification.

### G-43 — B (pass 2)

**Comparison source:** [Classical direct-limit localization of an injective endomorphism and its ascending HNN/mapping-torus description; #38 recorded proof](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7133834674).

Write K=union ker φ^n. For k∈K, φ^m(k)=1, and x=φ^(m−1)(k⁻¹)⋯φ(k⁻¹)k⁻¹ satisfies x⁻¹φ(x)=k. For arbitrary g, δ(kg)=g⁻¹δ(k)g δ(g), so δ(G) is saturated by K and its subgroup property is equivalent to the quotient. On the injective quotient A, pass to A∞=union φ^(−n)A with automorphism φ. If δ(z)∈φ^nA for z∈A then z∈φ^nA by iterating z=φ(z)δ(z)⁻¹ and injectivity. Hence δ(A∞)∩A=δ(A), and δ(A∞)=union φ^(−n)δ(A). Subgroup property passes both ways. In the mapping torus, commutators with the stable letter are exactly this δ-set (φ-invariance), up to convention/inversion. No new historical verbatim claim; B as direct standard construction with explicit elementary implications.

### G-63 — B (pass 2)

**Comparison source:** [Classical Clifford correspondence, cyclic inertia-quotient character extension, Gallagher's theorem and Brauer permutation lemma (Clifford theory, Encyclopedia of Mathematics; see #73 source)](https://encyclopediaofmath.org/index.php?title=Clifford_theory).

Let O_l count orbits of size l on Irr(K) under C_m. Each such orbit contributes m/l irreducibles of G: invariant characters extend to the cyclic inertia quotient by rescaling an intertwining operator to satisfy the power relation, and the m/l linear twists give all characters over it by Clifford/Gallagher. Brauer's permutation lemma gives equal fixed counts F(d) on K-classes and Irr(K), so F(d)=Σ_{l|d}l O_l. Then Σ_{d|m}J₂(m/d)F(d)/m=Σ_{l|m}(l O_l/m)(m/l)^2=Σ_l(m/l)O_l. No splitting assumption is used. Entire formula is a direct classical consequence; move to B.

### U-20261211-01 — B (pass 2)

**Comparison source:** [Standard compactness/finite intersection property and Alexander-quandle image formula; BCNW, Quandles with orbit series conditions (2020)](https://arxiv.org/abs/2004.10227).

For x in A_ω the compact nonempty sets D^n A intersected with D^(-1){x} are nested (because x∈D^(n+1)A). Their common point proves D(A_ω)=A_ω. The principal Alexander orbit terms are exactly D^n A, so the final cosets are connected in the algebraic sense. On Z₂ with f=−1, D=2 and images 2^n Z₂ are all strictly decreasing with intersection 0. This is a direct compactness and image-series consequence, not a new priority assertion. Move to B; nonabelian/profinite generalizations are not thereby settled.

### U-20261211-02 — C (pass 2)

**Comparison source:** [Classical ascent/descent equality and Fitting decomposition; finite-group version discussed in 2018 IMN exposition](https://www.oemg.ac.at/db/IMN/238).

Finite joint stabilization and semidirect decomposition are classical; finite kernel ascent alone does not force image stabilization (multiplication by 2 on Z). The recorded arbitrary-group theorem also gives the exact transfinite dichotomy r or ω, automorphy of the intersection, and the largest surjective subgroup. The inspected earlier sources do not explicitly cover that entire scope. Retain C, acknowledge the classical finite part, and do not claim priority for Fitting decomposition.

### Q-05 — C (pass 2)

**Comparison source:** [Horvat, The topological biquandle of a link, arXiv:1803.04546v3 (Nov 2019), p.1 and §3; Ishikawa, Knot quandles vs. knot biquandles (2020)](https://arxiv.org/pdf/1803.04546v3).

Horvat explicitly constructs a topological biquandle of a classical link which is a quotient of the fundamental biquandle, using two paths, not a general isomorphism for virtual links. Ishikawa's published abstract concerns recovering classical/surface-link biquandles from quandles. These are close prior art, not full coverage of the proposed virtual-link path-Wirtinger model with stable surface equivalence. Retain C; exact category and compatibility proofs still require specialist review.

### Q-18 — C (pass 2)

**Comparison source:** [Bardakov–Nasybullov–Singh, arXiv:1908.08301v1 (2019), p.24 following Proposition 4.24; Jespers et al. arXiv:2606.27056 (2026)](https://arxiv.org/pdf/1908.08301v1).

The source explicitly conjectures the free-quandle construction following a special lift of structures from trivial quandles. It does not show the full associated-quandle freeness or the indexed basis. June 2026 free-YBE work is a close lead (pass 1); a complete implication to this strong-biquandle statement is not established without comparing the categories and full text. Retain C.

### B-01 — C (pass 2)

**Comparison source:** [Bardakov–Nasybullov–Singh (2019), arXiv:1908.08301v1, p.6 Problem 2.4 and p.13; general universal-algebra equational reflection](https://arxiv.org/pdf/1908.08301v1).

The left adjoint is the routine congruence quotient imposing x over* y=x (with division operations), so generic existence should not be advertised as new. The source explicitly asks the adjoint question. The three-element no-right-adjoint argument addresses the other direction and was not found verbatim or as a complete earlier implication. Keep C for the compound row; a future statement-level split should distinguish the reflection from the obstruction.

### B-02 — C (pass 2)

**Comparison source:** [Bardakov–Nasybullov–Singh (2019), p.13 Problem 4.1; Ishikawa, Knot quandles vs. knot biquandles (2020), DOI 10.1142/S0129167X20500159](https://doi.org/10.1142/S0129167X20500159).

Earlier publication explicitly advertises an adjoint pair, and repository attributes existence of the left adjoint to Ishikawa (2020); the full theorem text remains unavailable, so exact theorem number/category comparison is not completed. The separate no-right-adjoint statement uses the three-element example and is not supplied by that abstract. Retain mixed C; no novelty claimed for known existence.

### B-03 — C (pass 2)

**Comparison source:** [Bardakov et al., Virtual and universal braid groups, their quotients and representations, arXiv:2107.03875v1 (2021), p.24 Proposition 5.2 and Problem 5.1](https://arxiv.org/pdf/2107.03875v1).

Prop.5.2 concerns the other family tilde φ_k, not tilde ψ_{k,k}; Problem 5.1 is stated for the latter. The n≥3 part also follows from B-04 by setting y=1 and l=k, but rank-two exact parameter classification is additional. Retain C for full compound row; do not double count overlapping n≥3 answers as independent discoveries.

### B-04 — C (pass 2)

**Comparison source:** [Bardakov et al., arXiv:2107.03875v1, p.24 Problem 5.2, generator formulas inspected](https://arxiv.org/pdf/2107.03875v1).

The original paper defines Aut(F_{n+1}) on n+1 generators, while the question prints F_{n−1}. The prior nonfaithfulness result for tilde φ_k does not settle all Ψ_{k,l}. Searched for follow-up by exact problem number/family, found no earlier uniform kernel word. Retain C; a complete external priority and kernel-word proof check remains.

### B-06 — C (pass 2)

**Comparison source:** [Bardakov et al., arXiv:2010.03162v1 (2020), p.9 Cor.1/Problem 1; Representations of Flat Virtual Braids by Automorphisms of Free Group (2023), Symmetry 15, 1538, §§3–4, Lemma 2 and Thm 4](https://www.mdpi.com/2073-8994/15/8/1538).

The 2023 paper explicitly identifies the 2020 representation as w(A,B)=B, shows containment of the kernel in FVP_n∩FH_n and proves a free rank-two subgroup of its kernel. Thus nonfaithfulness and containment are earlier facts, but not the full image K⋊(S_n×S_n) or finite normal generators of the entire kernel. Keep C; cite the 2023 work, not only the 2020 question.

### B-07 — C (pass 2)

**Comparison source:** [Bardakov et al., arXiv:2010.03162v1, pp.12–13 Thm 3/Problem 2; 2023 Symmetry paper 15,1538](https://arxiv.org/pdf/2010.03162v1).

The 2020 paper constructs Δ and excludes particular kernel words, then asks for the whole kernel. The later 2023 paper treats automorphism representations, not an explicit computation of ker Δ. Earlier upper containment/nonfaithfulness results are not the asserted equality with the derived-subgroup intersection. Retain C; full priority and representation computation need review.

### C-09 — C (pass 2)

**Comparison source:** [Maran–Reddy–Sharma–Tripathi (2018), Some results on a class of mixed van der Waerden numbers; public upstream pinned commit 5d69175, README explicit bound](https://github.com/igor9silva/open-math-agents/blob/5d69175e7bb3567f2906c3c437d5029ce904b7a9/research/erdos142/sublinear-prime-offset/README.md).

The upstream explicitly proves F(p)=p(p−1)+o(p) and O(p/log log p) offset, with formal checks reported. The repository 29 Nov upper bound O(p/log p) strictly strengthens that explicit estimate; the matching Ω(p/log p) is not implied by any such upper bound. Credit upstream grouped-step incidence construction. Keep C for matching order, not a proof of leading constant or fixed-length Erdős #142; external Lean report E-01 is not locally replayed.

### C-268 — C (pass 2)

**Comparison source:** [Lauret–Linowitz, NYJM 30 (9 May 2024), Question 4.10; Kao NOTE.md §5, Prop.5.6, Conj.5.7; Hexagon 2612.00642v1 (Dec 2026)](https://github.com/koolkao/lauret-linowitz-highest-volume/blob/main/NOTE.md).

Kao's inspected note states cubic relative-trace rigidity as a conjecture for h=3, k>3 after finite scans and explains the missing second symmetric invariant. The repository result claims an arbitrary-list B3 theorem, a strictly stronger scope including q=7 and no orbit assumption. The December Hexagon paper reports generic spectral uniqueness and small-totient classification, not arbitrary prime-conductor three-sum rigidity. No earlier theorem covering the full statement located. The original issue proof was inspected, but multiplicative independence and coefficient arguments were not independently audited; no priority or global Q4.10 claim.

## Cumulative outcome after pass 2

38 distinct numbered IDs compared. 9 transferred C→B, 28 remain C, one remains E. No new A assignments or independent novelty certifications. Continue the detailed comparison of exact prime-power metabelian orders (C-214), unrestricted free-object results and G-01/G-35, especially where full-text access remains a blocker. Other C entries are still unaudited by these targeted passes.


## Pass 3 — quandle congruences, conjugacy counting, twisted classes and GVZ groups (2026-12-11)

Eight additional C rows assessed. The decisions below concern novelty of the full statements, not independent proof certification.

### Q-46 — C (pass 3)

Comparison: [Bonatto–Stanovský, Commutator theory for racks and quandles (2021), §2](https://arxiv.org/abs/1902.08980); classical normal closure.

For connected Q, the displacement group acts transitively (write a word taking the basepoint to a point as a displacement times a power of its translation); G/Dis is cyclic and transitivity makes all translations conjugate, so their differences belong to G′. Thus Dis=G′. The orbit relation of any normal subgroup of Inn(Q) is a congruence: conjugation equivariance gives preservation of the orbit relation in both arguments. Killing the action of the normal closure of prescribed translation discrepancies is precisely the universal quotient imposing these equalities; a quotient is singleton iff this subgroup acts transitively, equivalently contains Dis if it is the kernel of the induced action, or after taking the kernel saturation. **Caution:** for the raw normal subgroup N, transitivity need not imply containment of Dis (e.g. distinct transitive normal subgroups of a permutation group). The indexed claim specifically uses the unsaturated N. Therefore the proposed B transfer is NOT justified without checking this extra implication for the specified discrepancy construction. Keep Q-46 in C pending that proof. The two-generator normal-generation statement follows by making the two generators equal in the quotient of G by their translation difference. No novelty inference for the standard congruence framework.

### G-18 — B (pass 3)

Comparison: [Fel’shtyn–Nasybullov, J. Group Theory 19 (2016), Lemma 6.1 and Conjectures 5.1, 6.5](https://www.degruyterbrill.com/document/doi/10.1515/jgth-2016-0004/html).

The published text explicitly gives the R-to-S conjecture implication and residual finiteness of the central quotient. For completeness, if g is not central choose h with [g,h] nontrivial, separate this commutator in a finite quotient F, and compose with F→F/Z(F); this kills Z(G) and detects g. Thus G/Z(G) is residually finite. The reverse conjectural implication is immediate: S(φ Inn(G))=R(φ̄)≤R(φ) by the quotient map, so S∞ implies R∞. The full equivalence is a direct consequence; move to B, not a resolution of either conjecture.

### G-20 — B (pass 3)

Comparison: classical commuting-pair identity |{(x,y):xy=yx}|=|G|k(G), e.g. [Gustafson's identity as discussed in The conjugacy ratio of abelian-by-cyclic groups (2025)](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/conjugacy-ratio-of-abelianbycyclic-groups/E1322068C5C88603AE58B3F2E568F4D2).

In section coordinates (a,h), (b,j), commuting requires hj=jh and (1−j)a−(1−h)b=α(j,h)−α(h,j). The homomorphism A²→A on the left has image I=(1−h)A+(1−j)A and each nonempty fibre has size |A|²/|I|. Summing and dividing by |A||H| gives the entire formula. Move to B; not a new solution of the prescribed-prime problem.

### G-34 — B (pass 3)

Comparison: classical commuting-pair identity and [Schur–Zassenhaus, Aschbacher, Finite Group Theory, chapter 6](https://www.cambridge.org/core/books/abs/finite-group-theory/extensions-of-groups-and-modules/D0EDCAB015F4E9A363461AFF1D9A6689); rank count G-33.

Fix commuting h,j in H and L=⟨h,j⟩. Any commuting lifts generate a finite abelian subgroup; its π(H)-part projects isomorphically to L and is a complement to K in KL. All complements are K-conjugate by Schur–Zassenhaus since L is abelian. There are |K|/|C_K(L)| such complements, each uniquely determined by the π(H)-parts of the lifts. Once normalized to L, the remaining π(K)-parts are exactly arbitrary commuting pairs in C_K(L). Thus there are |K|k(C_K(L)) commuting lifts; divide the sum by |G|. In the stated class-two model the centralizer is the fixed-coordinate model (coprime averaging gives exactness of fixed points), and counting its commuting pairs is the radical-rank formula. Move to B.

### G-50 — B (pass 3)

Comparison: classical permutation-module coinvariants (Brown, Cohomology of Groups, Ch. III); also [Chai, group cohomology notes](https://www2.math.upenn.edu/~chai/notes_clc_courses/nber_thy/620_f93.pdf).

T is a permutation action on N; the quotient of its permutation module by generator differences has one basis vector per orbit. The orbit of 1 is Dφ (in the stated inverse convention). Consequently dimension one iff Dφ=N. If W is a left ideal, the elements d−1 for d in Dφ lie in W, hence so do n−1 for all n in the subgroup generated by Dφ, which is N: the twisted cocycle identity shows the generated subgroup is normal. Thus W equals the augmentation ideal. Conversely the augmentation ideal is a left ideal and its quotient is one-dimensional. This is the complete elementary module implication, including finite generator differences, not an earlier verbatim assertion. Move to B.

### G-51 — B (pass 3)

Comparison: standard group homology exact sequence and permutation-module Shapiro lemma ([Chai, group cohomology notes](https://www2.math.upenn.edu/~chai/notes_clc_courses/nber_thy/620_f93.pdf); Brown, Cohomology of Groups, Ch. III).

For 0→I→ℤ[N]→ℤ→0, homology exactness gives H₁(G,ℤ[N])→G_ab→H₀(G,I)→H₀(G,ℤ[N])→ℤ→0. The last map is the augmentation on a free abelian group on orbits. Its kernel is zero iff the action is transitive, equivalently Dφ=N. In that case ℤ[N] is the permutation module induced from the stabilizer Fix φ, so by Shapiro the first map has image exactly the image of Fix φ in G_ab. This proves both equivalent criteria and the perfect-group case. Move to B.

### G-09 — S (pass 3)

Comparison: [Burkett–Lewis, GVZ-groups, Flat groups, and CM-Groups, C. R. Math. 359 (2021), 355–361](https://doi.org/10.5802/crmath.185), especially the discussion of derived length and metabelian examples; [Classification of GVZ and nested GVZ p-groups up to order p⁶ (2026)](https://doi.org/10.1515/jgth-2026-0151).

The 2021 article identifies finite flat groups with GVZ-groups, gives a nilpotency-class bound, and discusses the possibility of bounded derived length or metabelianity; the inspected construction examples there are metabelian. The 2026 classification is restricted to order at most p⁶. Targeted searches under both GVZ and flat terminology did not locate the full three-generator order-p⁹ exponent-p class-four derived-length-three family for all p≥5. Promote the specific family and its nonmetabelian conclusion provisionally to S. This does not certify the Lie algebra flatness or exhaust all earlier examples; the original repository proof still needs independent verification.

### G-21 — C (pass 3)

Comparison: [Gonçalves–Nasybullov (2017), original Problem 2 and affine counterexample mechanism](https://arxiv.org/abs/1705.06842), and G-05 comparison in pass 2. Targeted searches for locally finite exponent-four metabelian counterexamples did not identify an exact match, but the original affine example and the claimed square-zero module construction have not been compared closely enough to decide whether the entire result is a direct adaptation. Retain C; no positive novelty finding.

## Outcome after pass 3

Eight additional distinct IDs: five C→B (G-18, G-20, G-34, G-50, G-51), one C→S (G-09), two remain C (Q-46, G-21). Total 46 distinct detailed comparisons. Q-46 additionally requires a proof check of the raw normal-subgroup criterion; no claim of a counterexample to the specific statement is made. No proof evidence labels upgraded.


## Pass 4 — elementary implications, weighted exchanges and open-proof records (2026-12-11)

Eight additional distinct C entries assessed. Four complete direct deductions are transferred to B, two explicitly incomplete proof records to E, two retained C. No S promotion on the basis of an unsuccessful search alone.

### G-39 — B (pass 4)

Comparison: standard lower-central commutator calculus, including [GAP NQ manual, Chapter 2](https://gap-packages.github.io/nq/doc/chap2_mj.html), and the classical containment [γ_a(G),γ_b(G)]≤γ_(a+b)(G). The indexed tower starts with G_0=G and takes the inner twisted class of an element in the preceding subgroup. Inductively G_(i+1)≤[G_i,G_i]≤[G_i,G]≤γ_(i+2)(G). Consequently γ_r(G_i)≤γ_(r(i+1))(G), so the nilpotence class of G_i and of its quotient by the next tower subgroup is at most floor(c/(i+1)); the asserted abelian case follows immediately. Flatness ensures the twisted classes are subgroups in the stipulated tower; in the finite case the class size is the corresponding subgroup index of the centralizer by orbit-stabilizer, and section sizes are successive class-size ratios (with the initial group size at i=0). This is a complete direct implication, not a claim that the exact combined wording appeared previously.

### G-41 — B (pass 4)

Comparison: elementary crossed-homomorphism identity in the existing [G-14/G-31 cohomological framework](https://github.com/555tery/quandle-orbit-series/issues/37#issuecomment-7193416596). In A⋊B with A,B abelian, the commutator set for an element (a,c), up to a fixed action automorphism and signs, is (ρ_c−1)A + {(ρ_b−1)a:b∈B}. Thus the condition for c=1 is necessary and suffices for arbitrary c. For a central extension of abelian groups the commutator map against a fixed element is an ordinary homomorphism, since all commutators are central. More generally, if δ is a crossed homomorphism into an additive module, then b·δ(t)=δ(bt)−δ(b); if its image is additive, it is invariant. Conversely, by invariance choose u with δ(u)=b⁻¹·δ(t) and use δ(bu)=δ(b)+δ(t); inverses follow from δ(b⁻¹)=−b⁻¹·δ(b). Its additive invariant image is exactly the generated module. Transfer B.

### C-138 — B (pass 4)

Comparison: elementary finite p-group fixed-point counting, with contextual literature [Fixed Point Free Actions of Groups of Exponent 5](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/fixed-point-free-actions-of-groups-of-exponent-5/8F81F50D12CB4388AF86130F3E544330). The external article is a contextual lead, not asserted to contain the exact statement. Pick x outside the nontrivial locally finite normal subgroup F and 1≠f∈F. The subgroup P generated by f and its five conjugates under x is nontrivial, finite by local finiteness, and invariant under x. By Cauchy's theorem and exponent five it is a 5-group. The action of ⟨x⟩ on P has orbits of size 1 or 5, so the fixed-point count is a multiple of five and is at least five. Thus x centralizes a nonidentity element of F, violating strong isolation. The whole row follows from the elementary counting argument.

### C-51 — B (pass 4)

Comparison: standard alternating-circuit decomposition of symmetric differences of degree-constrained subgraphs, e.g. [Efficiently sampling the realizations of bounded, irregular degree sequences of bipartite and directed graphs (2018)](https://journals.plos.org/plosone/article?id=10.1371/journal.pone.0201995). For two 2-factors F,F′, the red and blue degrees of their symmetric difference agree at each vertex; pair incident red/blue half-edges and follow the pairings to obtain edge-disjoint alternating closed trails. Each toggle preserves degree two and changes weight by its independent signed edge sum. Execute all nonnegative changes before negative ones, so intermediate weights never fall below min(w(F),w(F′)). In the star augmentation, deleting the auxiliary vertex from a connected spanning 2-factor leaves a spanning Hamilton path and conversely; the auxiliary star edges have zero weight, so the threshold is unchanged. For a fixed weight, the maximum monochromatic degree-two cover in the doubled Cayley graph yields the reference weight after opening one edge, (n−1)w_max; subtraction gives the indexed budget. These are standard exchange and path-cycle-cover translations, not the open existence theorem. Transfer B.

### Q-53 — E (pass 4)

Comparison: [BCNW, Quandles with orbit series conditions (2020)](https://arxiv.org/abs/2004.10227) and the existing [reconstruction note](https://github.com/555tery/quandle-orbit-series/issues/1#issuecomment-7329427764). Surjective homomorphisms map orbit blocks onto the corresponding orbit blocks, by lifting translation words, and iteration preserves this property. The full row explicitly records a proposed inverse-limit reconstruction rather than a certified reconstruction theorem. Transfer E as an open-proof record, not a negative finding of novelty for the proposed Stone-space construction. A future complete theorem may be returned to C or S.

### U-20261211-10 — E (pass 4)

Comparison: [Li–Nasybullov–Yan (2 Dec 2026), original orbit-tree recognition conjecture](https://arxiv.org/html/2612.03141v1), already inspected in pass 1; the [marked Laurent relation-module argument](https://github.com/555tery/quandle-orbit-series/issues/117#issuecomment-7469379970) is explicitly labeled candidate handwritten proof. Transfer E as a proof checkpoint. This does not classify the claimed unrestricted-height two-orbit theorem as known, nor exclude future S status after closing proof obligations and comparing prior art. No independent proof verification was performed.

### G-06 — C (pass 4)

Comparison: [Gonçalves–Nasybullov (2017), On groups where the twisted conjugacy class of the unit element is a subgroup](https://arxiv.org/abs/1705.06842), original Problem 4 as recorded in #9, and [Burkett–Lewis (2021), GVZ-groups, Flat groups, and CM-Groups, Theorem A](https://archive.numdam.org/articles/10.5802/crmath.185/). The latter gives finite flatness/GVZ equivalence; finite nilpotence does not imply the claimed nilpotence of arbitrary two-generated infinite flat groups. Targeted searches under flat/GVZ and two-generator terminology did not produce an exact match; the original GN abstract was available through a search index but its arXiv page could not be opened in this pass. Retain C rather than promoting solely on limited search results. The stronger arbitrary-group scope merits a dedicated audit of the recorded proof and infinite-group prior art.

### Q-54 — C (pass 4)

Comparison: [Nikolov–Segal (2012), Generators and commutators in finite groups; abstract quotients of compact groups](https://www.maths.ox.ac.uk/node/21180), and [Nikolov–Segal (2007), On finitely generated profinite groups I](https://annals.math.princeton.edu/2007/165-1/p05). The 2012 abstract gives uniform products of relative commutators against fixed generators under stated hypotheses. To transfer that width to the indexed inverse-limit ordinary quandle-connectedness theorem one must also justify a uniform conversion of the relevant generator/commutator factors into words in actual coherent quandle translations. Finite topological generation alone does not immediately supply this conversion. The full theorem has not been deduced here and no counterexample is asserted. Keep C pending a precise hypothesis and proof comparison, not S merely for a new application.

## Outcome after pass 4

Eight additional distinct IDs: four C→B (G-39, G-41, C-138, C-51); two C→E (Q-53, U-20261211-10); two C retained (G-06, Q-54). Total 54 detailed comparisons over passes 1–4. This pass used targeted external searches and explicit elementary implications; it did not independently verify every repository proof or establish priority of the retained claims.


## Pass 5 — two-root recognition, operator filtrations and canonical localization (2026-12-11)

Six fresh C entries assessed and one earlier E decision revisited. External targeted search included the original LNY paper, the December 8 aiXiv report, cyclic augmentation quotient literature, and Cartesian-product Hamilton path literature. No independent proof replay.

### U-20261211-10 — S (pass 5; revision of pass 4)

Comparison: [Li–Nasybullov–Yan, arXiv:2612.03141 (2 Dec 2026)](https://arxiv.org/abs/2612.03141), [aiXiv:2612.03126 (8 Dec 2026)](https://aixiv.online/abs/2612.03126) and its [problem tracker](https://aixiv.online/problems/li-nasybullov-yan-conjecture-on-orbit-series-tree-recognition). The original height-at-most-two classification and the reported order-at-most-15 theorem / divisibility-defined family do not imply nonrecognition for every two-root finite tOS realization with nonabelian metabelian inner group, at unrestricted height and order. The repository's [log 6](https://github.com/555tery/quandle-orbit-series/issues/117#issuecomment-7469379970) gives a complete handwritten marked Laurent-module argument, and [log 27](https://github.com/555tery/quandle-orbit-series/issues/117#issuecomment-7551414322) explicitly rechecks the seed-change invariant and gives a shorter construction using the augmented degree group. In particular the normalized norm parameter is invariant because changing seeds multiplies both the commutator generator and parameter by the same unit; the visible central derived twist changes exactly one multiset entry while retaining tower indices. This is a substantive partial theorem, not merely an open proof checkpoint. Revise E→S provisionally. No exact external match was identified in the targeted search. The complete proof has not been independently certified; two-root nonmetabelian and general multi-root cases remain open. No priority claim for the classical relation module itself.

### U-20261211-12 — S (pass 5)

Comparison: same [LNY paper](https://arxiv.org/abs/2612.03141) and [aiXiv report/problem tracker](https://aixiv.online/problems/li-nasybullov-yan-conjecture-on-orbit-series-tree-recognition). Neither inspected scope supplies the exact all-prime arithmetic criterion b,e≤2s, |b−e|≤s (s=min(a,d)) for two primary height-at-most-three root profiles, including p=2, or nonrecognition for all realizable height-three primary profiles with second exponents at most two and arbitrary root count. The [log 70 construction](https://github.com/555tery/quandle-orbit-series/issues/117#issuecomment-7599051184) explicitly supplies the dyadic carry relation M c=−binom(M,2)(u+v), M=p^s, and solves the norm equations; the separation uses the log 6 invariant reviewed above. Promote the specific arithmetic classification and restricted multi-root theorem provisionally to S. Necessity and multi-root separation inherit earlier repository proof dependencies; no independent validation or exhaustive priority search, and no global height-three theorem.

### U-20261211-03 — B (pass 5)

Comparison: ordinary binomial expansion on a generalized fixed-point group, and the repository's [finite kernel ascent / image plateau theorem U-20261211-02](https://github.com/555tery/quandle-orbit-series/issues/6#issuecomment-7499056561). For x with D^(r+1)x=0, D=1−S, the expansion S^k x=Σ_(j=0)^r (−1)^j binom(k,j)D^j x and the reverse triangle inequality give liminf ||S^k x||/k^r ≥ ||D^r x||/r! under integer homogeneity. The assumed zero liminf forces D^r x=0. Thus the growth condition is a direct elementary test for kernel ascent at most r, and the orbit-depth statement follows from U-20261211-02 and the standard Alexander image formula. B for the direct criterion, with its internal dependency explicitly recorded; not an independent novelty finding for the plateau theorem itself.

### U-20261211-05 — B (pass 5)

Comparison: [A basis for augmentation quotients of finite abelian groups, J. Algebra (2011)](https://www.sciencedirect.com/science/article/pii/S0021869310004060), classical cyclic group ring augmentation filtration. Conjugation by a has permutation cycles of sizes 1 and 5 because a^5=1. Each length-five summand is the regular Z[C5] module. Writing t for the generator, its augmentation ideal I=(1−t) identifies with Z[t]/(1+t+...+t^4) by multiplication by 1−t. Consequently I^m/I^(m+1)≅Z/5 for m≥1 (multiplication by 1−t is injective on the cyclotomic domain and quotient by 1−t evaluates the norm polynomial at 1). Fixed-point summands give zero. Direct sums commute with image powers and quotient. Thus any nontrivial length-five orbit prevents a finite plateau; this detects centralization on the entire group or on an invariant subgroup K. The entire statement is a direct classical module calculation; transfer B, not a resolution of the residual Burnside problem.

### U-20261211-38 — B (pass 5)

Comparison: standard normal-subgroup orbit congruences for quandles and the elementary correspondence of group actions under quotient. In the [log 48 localization construction](https://github.com/555tery/quandle-orbit-series/issues/117#issuecomment-7586668315), M_S is a normal product of the omitted source normal closures. Its orbit relation is a quandle congruence: replacing a source by m·x conjugates its translation by m, which is trivial on the quotient. The omitted translations act trivially, so the retained rows generate the induced action and preserve transitivity of each retained root. Successive quotient by the image of another normal subgroup is exactly quotient by the product of the two normal subgroups. Hence R_S R_T=R_S for S⊆T, and surjections take inner orbits onto inner orbits at every level, so branch height does not increase. These directly give the indexed construction and functoriality; the more substantial gluing and reflector assertions in the source are NOT classified by this transfer. B for the precise indexed row.

### U-20261211-07 — C (pass 5)

The reported finite residue checks plus an analytic deficit-trace bound claim a uniform infinite-dimensional congruence-class theorem for order-11 lens spaces. A finite check in a proof does not by itself make the theorem E. No fresh lens-space literature comparison or certificate replay was conducted in this pass; retain C pending those checks. This is a screening record rather than a new external comparison.

### U-20261211-20 — C (pass 5)

Comparison: [Hamiltonicity of Cartesian products of graphs (2025)](https://link.springer.com/article/10.1007/s00373-025-03005-5), [Partitioning the Cartesian product of a tree and a cycle (2018)](https://www.sciencedirect.com/science/article/abs/pii/S0096300318301802). The latter reports a closely related sufficient traceability condition for T□C_n with a path containing all degree-(n+1) vertices, and C_n is a spanning subgraph of K_n for n≥3. This overlaps the unmarked sufficiency conclusion, but does not establish from the abstract alone the full specified-endpoint criterion and prescribed horizontal multigraph 2T−[a,b], including L=2. Retain C; inspect the full theorem and construction before choosing A/B/S. Do not claim the unmarked sufficiency condition as novel.

## Outcome after pass 5

Six fresh C entries: three C→B (U-20261211-03, -05, -38), one C→S (-12), two C retained (-07, -20). One E→S reconsideration (-10). Of the six fresh rows, five received a direct comparison/deduction and one (-07) was screened only. Cumulative 59 detailed comparisons plus one new screening record, not 60 detailed literature reviews. S remains provisional; evidence statuses are unchanged.


## Pass 6 — dense fair traversal, sparse certificates, tree products and elementary algebra (2026-12-11)

Six fresh C entries assessed and one earlier C decision revisited. Targeted external searches and explicit reductions; no independent proof or kernel replay.

### U-20261211-18 — S (pass 6)

Comparison: [Csaba–Kühn–Lo–Osthus–Treglown, Proof of the 1-factorization and Hamilton Decomposition Conjectures, arXiv:1401.4159 (2014), Memoirs AMS (2016), abstract (ii)](https://arxiv.org/abs/1401.4159); [Kao, Palomar 2026-11-28-000040, partial Fair Traversal results](https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-28-000040); [Left to Solve problem statement](https://lefttosolve.com/p/gillibert-fair-traversal). The 2014/2016 result gives Hamilton cycles and at most one perfect matching at degree d≥floor(n/2), but for sufficiently large n only. For even d in this range, deleting each edge in each cycle of a decomposition once gives a fair multiset (every original edge occurs n−1 times). This established subcase must not be claimed new. The extra perfect matching in the odd-degree decomposition does not by itself give equal Hamilton-path multiplicities. Kao's visible report covers several Cayley and product families, not the entire all-order degree-threshold class. The [repository log 47](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7570418699) asserts the exact all-order, both-parity threshold 2d≥n−1, using dual endpoint injections and a weight-flattening argument for equality. Its boundary argument is explicitly present. No earlier theorem covering that complete scope was found in the inspected sources. Promote provisionally to S for the full uniform threshold, not for Dirac's theorem or the large-order even-degree subcase. The underlying cover LP and all proof details remain subject to independent review; the Palomar registry abstract is truncated, so the complete companion formal library was not audited.

### U-20261211-22 — B (pass 6)

Comparison: [Villani, Optimal Transport: Old and New (2009), p.23, gluing lemma; cited and stated in Quantitative stability and error estimates for optimal transport plans (2021)](https://academic.oup.com/imajna/article/41/3/1941/5879877). The [repository log 69](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7589137657) fits exactly the finite chain gluing lemma. The cost of a walk is the sum of its local segment and crossing costs. Every global law induces local entrance/exit couplings and hence a lower bound by their separate minimum costs. Conversely, disintegrate each finite coupling at the shared marginal and multiply successive conditional probabilities; this constructs a consistent global law, with each pairwise marginal prescribed. Select a minimum-cost walk for each endpoint pair. Free terminal endpoints use their pointwise minima. Both directions and the joint transportation LP follow directly; B, not a result about arbitrary cyclic gluing or universal low-defect lifts.

### U-20261211-44 — B (pass 6)

Comparison: standard LP extreme-point support bound and total unimodularity of directed incidence matrices, [Schrijver, A Course in Combinatorial Optimization (2004), chapter on total unimodularity](https://www-users.cse.umn.edu/~reiner/Classes/Schrijver2004.pdf). The move vector delta lies in the zero-sum subspace of dimension k−1. Minimize cost over nonnegative move coefficients with sum one and mean delta zero. A negative minimizing vertex has s≤k positive coordinates, the corresponding delta matrix has rank s−1, and its one-dimensional kernel is generated by signed maximal minors. Each column is a sum of at most r directed incidence columns e_i−e_j, since the total positive mass is at most r. By determinant multilinearity and incidence total unimodularity each (s−1)-minor has absolute value ≤r^(s−1). Choose the common sign giving positive integers; the cost is a negative integer. This reproduces the full indexed quantitative bound from classical facts, with no existence guarantee for a descent.

### G-40 — B (pass 6)

Comparison: standard crossed-homomorphism identity in [repository #37](https://github.com/555tery/quandle-orbit-series/issues/37#issuecomment-7182738456), and elementary group quotient calculus. Write D=d(G). The identity d(gh)=h^−1 d(g) h d(h) shows that if D is a subgroup then it is normal. In that case d(P)=D∩A is normal and equals L; because G/A is abelian, [D,G]≤D∩A=L. Conversely if d(P)=L and all d(g) are central mod L, the image of d modulo L is a subgroup (the cocycle becomes an ordinary homomorphism). Moreover d(pg)=g^−1 d(p)g d(g) for p∈P gives the entire coset Ld(g) in D, since d(P)=L is normal. Thus D is the full inverse image of that quotient subgroup and is a subgroup. This direct elementary implication covers the general nonabelian-A scope; B.

### U-20261211-59 — B (pass 6)

Comparison: classical deterministic functional-graph decomposition into preperiodic paths and cycles, and the elementary affine slope 3^s/2^l of a fixed Collatz parity word. In [AR-007](https://github.com/555tery/quandle-orbit-series/issues/119#issuecomment-7586688109), extend the two certificates to the same clock on the second arm; extending both arms by the same continuation preserves their slope ratio. The first-arm clocks must agree in the absence of a periodic tail. If they differ, their difference is a multiple of the minimal cycle length, and the odd-step-count difference is the corresponding multiple of the cycle's odd count. This gives exactly the cyclic slope coset; every power is attained by continuing one arm around the cycle. No nonidentity self-germ in the aperiodic case. The multiplier is strictly between zero and one by the positive affine cycle intercept (and hence has infinite multiplicative order). Transfer B as a direct consequence of deterministic clock alignment and affine word calculus, not a statement that all components have descending certificates or that the exact terminology occurred earlier.

### U-20261211-45 — C (pass 6)

Comparison: [Letchford–Reinelt–Theis, Odd Minimum Cut Sets and b-Matchings Revisited (2008)](https://doi.org/10.1137/060664793), recalling the capacitated b-matching blossom inequalities. The ordinary degree/box/blossom polytope and dummy-vertex augmentation are established machinery. However, the indexed theorem specifically reduces all odd-set inequalities in the invariant orbit profile to the listed odd proper component blocks and degree-one crossing orbits, with an exact number r of paths. The original [log 57](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7586280108) uses additional quotient edge-connectivity and parity reductions, not contained in the general b-matching theorem alone. Retain C until those reductions and their nearest symmetry-reduced polytope literature have been audited; neither B nor S justified solely by the present comparison.

### U-20261211-20 — B (pass 6; revisit of pass 5)

Comparison: [Partitioning the Cartesian product of a tree and a cycle (2018)](https://www.sciencedirect.com/science/article/abs/pii/S0096300318301802) explicitly proves traceability of T□C_L under the maximum-degree/path condition, and hence of T□K_L for L≥3. The complete endpoint refinement in the index follows by direct elementary tree traversal, as can be checked in [log 62](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7587504463). Each edge separates the tree, hence the horizontal projection crosses spine edges an odd number of times and all others a positive even number. Minimum visit counts at v are deg(v)−1 for spine interiors and deg(v) otherwise; at most L visits can be used. For sufficiency, use an Euler trail of 2T−[a,b]. Assign distinct fibre labels to successive visits at spine vertices, matching the incoming spine label and using a fresh label within a split visit for any spare layers. Each excursion now has two distinct prescribed boundary labels. Recursively at an off-spine vertex of degree t≥2 assign t distinct transition labels in the cyclic incident-edge order, with the two parent transition labels fixed; if spare layers remain insert them within a visit, updating its departure label. At a leaf traverse the clique from the prescribed arrival label to the distinct return label using all other labels. This visits every product vertex once and projects to the prescribed trail, including L=2. For coincident endpoint projections the visit bound gives deg(v)≤L everywhere, so distinct endpoints suffice as well. The global criterion follows by extending a path containing all degree-(L+1) vertices to leaves. The older sufficiency theorem plus explicit elementary Euler/label refinement suffices for B, without claiming the earlier paper stated the marked version verbatim. The full older text was not inspected.

## Outcome after pass 6

Six fresh C entries: four C→B (U-20261211-22, -44, G-40, U-20261211-59), one C→S (-18), one retained C (-45). Revisited U-20261211-20 C→B. Cumulative 65 distinct detailed comparisons and one screening record, plus the revisit. No independent proof-status upgrades.


## Pass 7 — FC character criteria, filtered linear algebra and cyclotomic obstructions (2026-12-11)

Eight fresh C entries assessed. Seven direct consequences and one retained research candidate. Sources inspected through available abstracts/search excerpts; explicit complete deductions supplied for transfers rather than assuming that a shared technique establishes priority.

### G-56 — B (pass 7)

Comparison: [Burkett–Lewis, GVZ-groups, Flat groups, and CM-Groups (2021), Theorem A](https://www.numdam.org/articles/10.5802/crmath.185/), finite case; classical Kawada–Itô idempotent probability theorem (recalled in [Analysis for idempotent states on quantum permutation groups, 2025](https://link.springer.com/article/10.1007/s11040-025-09511-5)); standard extremal trace and central multiplicativity. For finite conjugacy class C, a=|C|^−1 sum C is central. If C is a coset of a finite normal subgroup H, a*a is its averaging projection. Every extreme tracial state is multiplicative on the centre: a nonconstant central positive contraction would decompose the state into distinct normalized central-weighted tracial states. Thus a*a being a projection gives |χ(g)| in {0,1}. Conversely this modulus condition makes every extreme trace vanish on (a*a−(a*a)^2)^2; by Krein–Milman the regular trace also vanishes there. Its value is the squared ℓ² norm of the coefficients of the self-adjoint group-ring element, proving idempotency even if the full C*-algebra's regular representation is not faithful. By Kawada–Itô (or finite support closure and the maximum-atom identity), a*a is uniform on a finite subgroup H. Its support is C^−1C, and its coefficient at 1 is 1/|C|, so |H|=|C| and C is exactly one coset of H. Conjugation invariance makes H normal. This reproduces the unrestricted-discrete-group FC-element criterion in [the recorded proof](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134544011). B as a complete classical implication; no assertion that the infinite formulation previously appeared verbatim. Not a criterion for infinite conjugacy classes.

### G-57 — B (pass 7)

Comparison: [Caranti–Dalla Volta–Sala, Abelian regular subgroups of the affine group and radical rings (2006)](https://arxiv.org/abs/math/0510166) for related radical-ring machinery, and the elementary split-extension criterion G-41 (pass 4). The cited paper concerns regular affine groups, not directly the entire indexed flat semidirect product. To derive the row, the G-41 criterion is that (U−1)a is additive for each a. Its additive span is Ia because the additive span of U−1 is already an ideal in R=Z[U], using v(u−1)=(vu−1)−(v−1). Passing to R/Ann(a) therefore gives U_a=1+I_a. As all these elements are units, I_a lies in the Jacobson radical. A faithful cyclic submodule makes the quotient R itself, and the equality then suffices for every R-module. If A is cyclic and faithful, A≅R. This gives exactly the stated cyclic-module radical-ring construction (with R=Z·1+I since R is generated by U); radical containment alone is not sufficient. Transfer B, not A, because the exact earlier wording was not found. See [original calculation](https://github.com/555tery/quandle-orbit-series/issues/38#issuecomment-7134544011).

### U-20261211-14 — B (pass 7)

Comparison: classical simultaneous adapted bases for a subspace and a flag, standard rank-nullity (related flag rank formalism in [Frames and Grassmannians, §3.3](https://library.impa.br/cbm/25CBM/25CBM_10.pdf); search excerpt only, not an asserted exact source). The row assumes admissible prescribed ranks 0≤δ_k≤d_k, as in [log 77](https://github.com/555tery/quandle-orbit-series/issues/117#issuecomment-7610626490). On layer k, choose a rank-δ_k map onto the new target quotient. Its restriction to the u_k-dimensional subspace may have any rank a from max(0,δ_k−d_k+u_k) to min(δ_k,u_k), by choosing bases. If the already constructed lower rank is t, the u_k−a remaining directions can freely add b=0,...,min(u_k−a,r_(k+1)−t) lower image dimensions. Thus the attainable interval is [t+max(0,δ_k−d_k+u_k), min(t+u_k,r_k)]. Successive t produce consecutive/overlapping integer intervals. Iterating gives the exact stated L and R, not merely bounds. This is a direct elementary flag rank calculation. B applies to this row only, not the additional quandle separation theorem of log 77.

### U-20261211-17 — B (pass 7)

Comparison: classical adapted-basis argument and integral transportation/Hall feasibility for a triangular bipartite graph. In [log 81](https://github.com/555tery/quandle-orbit-series/issues/117#issuecomment-7611486189), set u_k=dim(U∩W_k)/(U∩W_(k+1)) and v_k=d_k−u_k. Assign each U-basis vector of depth j a maximal image depth k≥j, with δ_k total assignments to column k. A deeper assignment needs a complementary basis vector at depth k. First reserve max(0,δ_k−v_k) diagonal assignments (at most u_k by δ_k≤d_k), then solve triangular transportation with row supplies u_j minus reservations and column demands δ_k minus reservations. The prefix Hall inequalities are exactly sum_(j≤k)δ_j≤sum_(j≤k)u_j, or r_(k+1)≥dim(U∩W_(k+1)); greedily fill columns in increasing order. Residual column demands are at most v_k, so distinct complementary vectors suffice. Keep identity on U and map those complementary vectors to their assigned U-vectors, others to zero. This proves sufficiency; necessity is immediate. The stated fixed-extension local test then follows by factoring a stabilizer quotient map into V/U_i through the elementary abelianization of the centralizing preimage and applying this retraction criterion, with the original factorization/centralization hypotheses intact. B for this exact linear test, not a universal lifting or nonrecognition theorem. No novelty claim for the broader socle reconstruction.

### U-20261211-53 — B (pass 7)

Comparison: [Bézout's identity for cyclotomic polynomials over the integers (2011)](https://boa.unimib.it/retrieve/e39773b2-2aef-35a3-ae053-3a05fe0aac26/Previtali-ExGcdCyclotomicPoly.pdf), classical resultant Bézout identity; [rStation paper 22, Universal half-word resultants for even cyclotomic factors](https://rstation.ai/problems/collatz/papers/22) as close Collatz prior art (not asserted to cover every aligned partition). For X=2^l,Y=3^s, z=X/Y modulo Q_d is defined since Y is a unit. Phi_d(z)=0 and the geometric sum of all k powers vanishes for d>1 dividing k. Therefore the aligned intercept is congruent to Y^(k−1)gP(z) modulo Q_d. Integer polynomials A,B satisfy A Phi_d+B P=R_d; reducing modulo gcd(Q_d,C) gives gcd(Q_d,C)|gR_d (multiply by g and use the unit Y). Primewise valuation comparison using Q_d|D yields Q_d/gcd(Q_d,gR_d)|D/gcd(D,C), hence Q_d|bgR_d for any realizing b. This is the entire indexed claim and does not multiply overlapping factors. Move B; distinct ramp exclusions elsewhere in AR-001 are not classified here. [Source](https://github.com/555tery/quandle-orbit-series/issues/119#issuecomment-7585202852).

### U-20261211-54 — B (pass 7)

Comparison: same classical resultant identity and [Collatz cycles of small discrepancy span (Dec 2026), §7](https://aixiv.online/html/2612.00005v1) for periodic block identities (not a claim of exact earlier publication). The exponent change of coordinates is the unimodular matrix with determinant lv−su=1: multiplying z^(vL_i−uS_i)w^(lS_i−sL_i) gives 2^L_i/3^S_i exactly. The composed intercept divided by 3^S is consequently a Laurent polynomial in z with coefficients in Z[1/6]. Clearing coefficient denominators and negative powers multiplies its value by units modulo D=2^L−3^S. At each homogeneous cyclotomic factor Q_t, evaluate the resultant Bézout identity at z, obtaining gcd(Q_t,C)|Res(Phi_t,H). The same valuation argument as U-20261211-53 gives the exact denominator divisor. This is a complete direct extension via the classical identity and unimodular substitution. B; no general b=1 exclusion and no transfer of the additional local-surgery theorems in AR-002. [Source](https://github.com/555tery/quandle-orbit-series/issues/119#issuecomment-7585531070).

### U-20261211-55 — B (pass 7)

Comparison: classical affine Collatz word growth and deterministic parity cylinders. The [AR-003 source](https://github.com/555tery/quandle-orbit-series/issues/119#issuecomment-7585785019) itself does not claim novelty for this indexed restriction. A positive nonperiodic integer trajectory escapes every finite set (any repeated value forces periodicity); hence the mean logarithmic correction on odd steps, log(1+b/(3n_j)), tends to zero by Cesàro. The growth identity log n_N=log n_0+S_N log 3−N log 2+o(N) and n_N≥1 imply liminf S_N/N≥log_3 2. A periodic reference of odd density s/l has odd count (s/l)N+O(1); its mismatch count bounds the absolute difference. This gives the stated density bound. If parity agrees forever after a finite clock, compare with the rational reference scaled by b, clearing its fixed odd denominator: the initial discrepancy is divisible by 2^m for every m because the matching affine word has odd numerator multiplier. Thus it vanishes and the actual trajectory is periodic, contradiction. B for the indexed row; the stronger logarithmic mismatch estimate in the source is not classified here.

### G-82 — C (pass 7)

Comparison: [The width of verbal subgroups in profinite groups (2008)](https://ora.ox.ac.uk/objects/uuid%3A01075c36-c7e6-4def-9647-86b4346e4726), [Strong conciseness in profinite groups (2020)](https://doi.org/10.1112/jlms.12342), and the earlier flat-width problem of Gonçalves–Nasybullov. The inspected results concern finiteness of verbal width, not equality of exact integral widths for two finitely generated torsion-free flat metabelian nilpotent groups with both profinite and rational Malcev completions isomorphic. No exact match surfaced in targeted searches, but the nonprincipal-ideal construction and the local/global width literature need closer comparison before assigning S. Retain C. This is not a proof review of the construction and not a claim that every finite quotient distinguishes these groups.

## Outcome after pass 7

Eight fresh C rows: seven C→B (G-56, G-57, U-20261211-14, -17, -53, -54, -55), one retained C (G-82). Cumulative 73 distinct detailed comparisons and one screening record. No new S assignment or independent proof certification. No row removed and no stable ID reused.


## Pass 8 — integral word-width obstructions, Smith generation and modular algorithms (2026-12-11)

Six fresh C rows and one previously retained C row reconsidered. The comparison distinguishes the known arithmetic genus mechanism from the specific exact verbal-width obstruction.

### G-82 — S (pass 8; revisit of pass 7)

Comparison: [Grunewald–Pickel–Segal, Polycyclic groups with isomorphic finite quotients, Ann. Math. 111 (1980), 155–195](https://math.ivanovo.ac.ru/tg-seminar/archives/Grunewald-Pickel-Segal/1980a.pdf), [Genus for groups (2010)](https://www.sciencedirect.com/science/article/pii/S0021869310002462), [Torsion-free nilpotent groups of small Hirsch length with isomorphic finite quotients (2023)](https://www.sciencedirect.com/science/article/abs/pii/S0021869323003186), and [Casacuberta et al., discussion of Grunewald–Scharlau and ideal-class genera, §3](https://www.ub.edu/topologia/casacuberta/articles/ccs.pdf). These establish or discuss the classical genus phenomenon and ideal classes in quadratic orders. The earlier width literature in pass 7 deals with finiteness of verbal width, rather than the precise obstruction to width one. The searches for commutator width, word values, nilpotent genus and local-global ideal obstructions located no exact earlier result in the scope of the indexed theorem. This comparison uses abstracts and indexed excerpts, not a full survey of every genus paper.

Re-read both complete repository arguments [nonprincipal-ideal construction](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152943996) and [separate integral word-membership example](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152885078). For k>=4, r=k−1, take O=Z[s], s²=−5, I=(2,1+s), I²=2O and I nonprincipal (a generator would have norm 2). The truncated ring R=Z+It+...+I^r t^r has positive ideal J. In the scalar-affine group R^+⋊(1+J), fixed-element commutator sets are the ideals (u−1)R+Ja, and the weight-k word values are exactly pure r-fold products in I^r t^r. The element 2^ceil(r/2)t^r is not one word: factoring it into r elements x_i of I would give a product of r proper integral ideals (x_i)I^−1 equal to O for even r or I for odd r, impossible (I is maximal and I^r≠I for odd r>=3). Two words suffice since 2^(r−1)I+(1+s)^(r−1)I=I^r, as checked at all rational primes. Replacing I by O gives width one. Both groups have d=2r+1 by the principal-unit filtration and cyclic translation module, and class r+1. Local generators of I_p produce graded ring isomorphisms over Z_p; the recorded truncated binomial root argument proves cofinality of the congruence kernels, giving isomorphic profinite completions, and rationalizing gives the same uniquely divisible Malcev group. This explains the exact new scope rather than claiming novelty of the ideal-class mechanism itself. The separate quadratic-form construction gives an explicit word value obstruction even when rational and every finite-quotient membership tests succeed. Its local lifting and zero-sum-square obstruction are recorded in the second source. Provisional S for the full width/non-detection theorem and specific integral word obstruction. No independent expert certification, and no implication for the extremal-across-all-groups width conjecture.

### G-27 — B (pass 8)

Comparison: classical Smith normal form and the structure theorem for finitely generated abelian groups. For torsion-free B, the coefficient array of a multilinear map generating B has gcd 1. Flatten along the first argument; the first Smith invariant factor is 1, so a row combination is primitive (unimodular column operations preserve content). Contract the first argument with that row combination, preserving content 1; repeat for each argument to obtain a primitive actual pure value. Quotient by it and induct on rank. For B with torsion, d(B)>rank B and the primes achieving dim B/pB=d(B) are finite and nonempty. At each choose a pure value nonzero mod p, possible since the values generate. CRT on argument coordinates combines all choices; quotient by that value decreases the maximal generator dimension by at least one, so induction gives the full bound. The lower bound is the definition of d(B). This is a direct constructive deduction, including mixed torsion, rather than a claim of prior verbatim publication. [Source](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152467719).

### G-70 — D (pass 8)

Internal dependency: this is the application of G-27 in the same [proof comment](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7152467719), using standard commutator-layer multilinearity, finite presentation of finitely generated nilpotent groups, central chief factors of flat groups, and the Witt formula. Choose d_j=d(γ_j/γ_(j+1)) actual simple commutators using G-27; their normal closure K satisfies γ_j=Kγ_(j+1). In G/K the remaining image N is finitely normally generated (quotient is finitely presented nilpotent), and N=[N,G/K]. If nontrivial, choose a maximal proper invariant subgroup of N by finite normal generation. The resulting minimal normal factor is central by flatness, contradicting relative perfectness. Thus K=γ_j. The product of flat fixed-prefix commutator subgroups for d_(k−1) normal generators is γ_k, since killing it centralizes those generators and their normal closure. Alternatively use d_k chosen weight-k values and the same lifting argument. This gives the min bound and Witt bound. D is an explicit internal application of the G-27 argument, not an assertion that the exact bound is externally known; retain its full statement and links. The original sharp-width problem remains open.

### G-38 — B (pass 8)

Comparison: [Nicotera, 2024, §2](https://link.springer.com/article/10.1007/s00013-024-02025-6), as identified in the [recorded source check](https://github.com/555tery/quandle-orbit-series/issues/41#issuecomment-7132248799). For the retraction r:G→H, θ=iαr satisfies r(d_θ(g))=d_α(r(g)); the image of a subgroup under a homomorphism would be a subgroup. For the published scalar-action family at n=3, take its retract H=<a,y>, with a of order p³, y of order p² and yay^−1=a^(1+p). For odd p, α(a)=ay^p, α(y)=y respects the order and conjugation relations by (1+p)^p=1+p² mod p³ and p|binom(1+p,2); it is bijective, since on exponents i it is i→i+p² binom(i,2) and the y exponent is translated by pi. Consequently d_α(H) has coordinates (p² binom(i,2),pi), with i mod p, and contains (0,p) but not (0,2p). This proves the claimed all-odd-prime deduction from the previously published family. B, not A: exact earlier publication of the retract argument not established.

### B-22 — B (pass 8)

Comparison: [Gonçalves–Guaschi–Ocampo, Quotients of the Artin braid groups and crystallographic groups, arXiv:1503.04527 (2015)](https://arxiv.org/abs/1503.04527), published [J. Algebra (2017)](https://www.sciencedirect.com/science/article/pii/S0021869316304173), Theorem 3 and Corollary 4 (earlier source check in repository). Odd-order permutations admit lifts of the same order, already contradicting the purported fixed-point torsion restriction. For the specific word σ₁σ₂^−1, its cube is pure and has zero signed pairwise crossing numbers: successive factors permute the first three strands cyclically, and each of the three unordered pairs gets one positive and one negative crossing. Other strands contribute no crossing. Thus the cube lies in P_n′ and the projected 3-cycle forces exact order three. This is a direct standard abelianization calculation, not A because the precise word was not verified verbatim in prior literature. [Repository correction](https://github.com/555tery/quandle-orbit-series/issues/28#issuecomment-7160298069).

### U-20261211-25 — B (pass 8)

Comparison: classical Hensel lifting for simple roots and elementary square tests in Z/p^k. [Recorded algorithm](https://github.com/555tery/quandle-orbit-series/issues/115#issuecomment-7420280353). For odd ℓ, the quadratic formula gives admissible sums iff S²−4N is square. A residue class is decided as soon as the nonzero discriminant valuation and first unit digit are known. Unresolved classes satisfy the zero discriminant congruence, with at most two simple roots per depth because gcd(N,ℓ)=1; hence O(ℓk) visited/output classes. At 2, put S=2t. Then a unit factor pair exists iff t²−N is square mod 2^k (r=t+w,s=t−w, opposite parity of t,w forced by odd N). The square test is even valuation and unit ≡1 mod 8, truncated to the available one or two unit bits. At depth h>=4 an unresolved class has t²=N mod 2^(h−1), giving at most eight residues mod 2^h by the at-most-four odd square roots per modulus. This gives O(k) classes and final exact decisions at h=k−1. Thus the stated compression bounds follow entirely from standard local square criteria and bounded root branching. No overall factoring improvement, and no independent replay of the reported exhaustive tests.

### U-20261211-26 — B (pass 8)

Comparison: elementary residue-class decomposition and Euclidean floor-sum algorithm. [Recorded source](https://github.com/555tery/quandle-orbit-series/issues/115#issuecomment-7421135131) explicitly assumes the prior floor-sum routine and a fixed modulus. A unit pair satisfying xy=N mod m is uniquely in one of φ(m) lattice translates (r,Nr^−1)+mZ². In each positive rectangle independent integer coordinate intervals are obtained by ceiling/floor clipping, so counts multiply and extrema occur at the corners. Substituting x=r+mi,y=s+mj into the four original McCormick inequalities gives a rational polygon with a fixed number of sides; split its vertical slices at the finitely many envelope breakpoints. Each slice count reduces to sums of floors of rational affine functions over integer intervals, evaluated by the Euclidean algorithm in O(log C) arithmetic operations. Sum over φ(m) translates. This gives exactly the stated complexity model, not bit complexity or a factoring algorithm. B for direct elementary composition; reported numerical tests not replayed.

## Outcome after pass 8

Six fresh C rows: five C→B (G-27, G-38, B-22, U-20261211-25, -26), one C→D (G-70). One previously compared C row G-82→S. Cumulative 79 distinct detailed comparisons and one screening record, plus the G-82 revisit. No independently certified proof or exhaustive novelty determination. All numbered IDs retained.


## Pass 9 — quandle lifts, finite approximation, and free YBE noninjectivity (2026-12-11)

Seven previously unclassified C rows from the quandle section assessed. This is the first audit using the split category files. Classification changes concern the precise existing rows; no proof-status upgrades.

### Q-38 — S (pass 9)

Comparison: [Jespers–Letourmy–Properzi–Trombetti–Van Antwerpen, Free Skew Braces and Free Solutions of the Yang–Baxter Equation, arXiv:2606.27056 (June 2026)](https://arxiv.org/abs/2606.27056), [accessible full-text copy, Question 3.9, Theorem 5.9 and Corollary 5.10](https://www.researchgate.net/publication/408106281_Free_Skew_Braces_and_Free_Solutions_of_the_Yang--Baxter_Equation). The accessible June text asks whether the unrestricted free nondegenerate bijective solution embeds in its structure group. Its later sections show noninjectivity of free solutions in the right-nilpotent class-two category; that restricted conclusion does not by itself imply noninjectivity in the unrestricted category, because a quotient can identify elements that were distinct in the free object. [Lebed–Vendramin, On structure groups of set-theoretic solutions, arXiv:1707.00633](https://arxiv.org/abs/1707.00633) provides earlier context for noninjective solutions, not the unrestricted free-object conclusion. Targeted searches did not locate an earlier complete unrestricted answer.

The [repository proof of November 25](https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7164042197) is short and can be rechecked directly. In the free solution on any nonempty X choose x∈X and set y=λ_x^−1(x), z=ρ_y(x). Its structure-group relation is xy=xz since r(x,y)=(x,z), hence the images of y,z coincide by cancellation. The two-element solution r(a,b)=(b,1−a) is bijective and nondegenerate, and the two braid words both send (a,b,c) to (c,1−b,a). The free morphism taking x to 0 sends y to 0 and z to 1; therefore y and z are distinct. This proves noninjectivity for every nonempty generator set, with no nilpotence hypothesis. The specific new scope is a negative answer to the unrestricted Question 3.9, not the already-known phenomenon of noninjective individual solutions. Provisional S; the inspected full-text copy still poses the question, but later revisions and the entire literature have not been exhaustively checked. No independent specialist certification. Does not concern the different free strong-biquandle category.

### Q-15 — B (pass 9)

Comparison: [Jedlička–Pilitowska–Zamojska-Dzienio, The construction of multipermutation solutions of the Yang–Baxter equation of level 2, arXiv:1901.01471](https://arxiv.org/abs/1901.01471), especially the abelian-group and constant-matrix construction for distributive solutions. The exact quotient presentation follows directly from the cycle-set identity: if translations are constant on orbits of their generated action, the cycle-set relation reduces to pairwise commutativity of translations. The faithful permutation group A is abelian, each transitive orbit identifies with A/H_i, and the common translation on source orbit i is a_i. Faithfulness is intersection H_i=0; generation is generation of A by the a_i. Conversely such data give commuting translations and bijective diagonal (on each orbit translation by its own a_i). Any isomorphism conjugates the faithful action group, permutes orbits and maps stabilizers and marked translations accordingly; its equivariant maps on individual cosets differ only by arbitrary choices of image origins. Independent coset translations are automorphisms. This proves the full finite subclass statement via the classical constant-action decomposition, not a classification of all cycle sets. B rather than A because exact earlier verbatim formulation of all isomorphism data was not verified. [Source](https://github.com/555tery/quandle-orbit-series/issues/12#issuecomment-7129942957).

### Q-20 — B (pass 9)

Comparison: elementary completion of a partial permutation and a finite partial matching. [Source](https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7163368017), section C. For every old row missing a diagonal witness, add one fresh column (also a new row label) and put the row label in that column of the old row. Old rows now have distinct matched columns. Pair remaining new rows bijectively with unmatched columns and put their diagonal outputs there. Complete each partial injective row independently to a permutation by pairing unused inputs and outputs. No new diagonal witness can occur because its output is already assigned. A finite set of free-table symbols has a finite union of defining histories; completing that partial table and using universality separates the symbols by induction along their histories. This is the full elementary completion lemma; it does not classify the residual-finiteness theorem Q-21. B; no earlier exact table terminology asserted.

### Q-50 — B (pass 9)

Comparison: standard kernel action on coset spaces and compactness of finitely generated congruences (finite presentation). [Source](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211811497), section 3. If an active quotient imposing X C X^−1=a induces an injective coset map, its kernel fixes the original marked coset, so X C X^−1 a^−1∈⟨a⟩. Then C is conjugate to a power of a, contradicting the active-step assumption. Consequently the presentation congruences on the fixed free two-generator quandle increase strictly. Their directed union cannot be generated by finitely many pairs: any finite set of generators of the union is already in one finite-stage congruence, which then equals the union, a contradiction. Finite presentability on any finite generating set implies finite presentability on the fixed two-generator set by adding finite defining relations and eliminating the other generators. This is a direct general algebraic implication. B, conditional on infinitely many active steps; no proof that the sequence is infinite.

### Q-51 — B (pass 9)

Comparison: standard local embeddability into finite groups, [Bradford, Quantifying local embeddings into finite groups, J. Algebra (2022)](https://www.sciencedirect.com/science/article/pii/S0021869322002460), and elementary quandle translation identities. [Source](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211771607), sections 1 and 3. On a finitely generated quandle every inner-group element is a word in the finitely many generating translations, by equivariance. To preserve a finite partial multiplication table and inequalities, include all intermediate evaluations on the quandle generators for the finitely many word equalities and inequality witnesses. Local embedding into a finite quandle preserves these evaluations. Restrict to the subquandle generated by the marked images; agreeing on its generators forces the translation automorphisms to agree everywhere, so the chosen words give a local embedding into its finite inner group. Conversely, for a faithful quandle, the injection x↦L_x and identity L_(x▷y)=L_x L_y L_x^−1 convert a finite group local embedding (including intermediate products and inverse elements) into a quandle local embedding in the finite conjugation quandle. The limit counterexample is the dihedral operation 2x−y on odd cyclic groups: every fixed term equality eventually agrees with integer equality, but the integer operation preserves target parity while finite odd cyclic groups are connected. Entire statement follows directly; B, not an assertion of an earlier exact quandle theorem or a residual-finiteness criterion.

### Q-09 — D (pass 9)

Internal dependency: Q-01 (pointwise extension theorem) and [repository rack-reflection argument](https://github.com/555tery/quandle-orbit-series/issues/5#issuecomment-7129938741); compare the usual kink-map quandle reflection and [BCNW, Quandles with orbit series conditions](https://arxiv.org/abs/2004.10227). Each subrack orbit-series term contains the full forward and backward kink orbit of each of its points, since the kink and inverse kink are L_x(x) and L_x^−1(x), and translations are constant along kink orbits. Thus all terms are saturated, and surjectivity of translation-word lifting gives exactly the reflected series. Stabilization indices agree. For a rack epimorphism take the full inverse image of the kink orbit of the marked base element, rather than a possibly non-subrack point fibre. Its reflection is the appropriate quandle fibre; apply Q-01 there and use equality of stabilization depths. This is an internal transfer of Q-01, not a separate independent novelty claim. D; rack hypotheses and enlarged-fibre distinction retained.

### Q-19 — D (pass 9)

Internal dependency: Q-31, the free-quandle lifting lemma in the same research thread, and [Ivanov–Kadantsev–Kuznetsov, Subquandles of free quandles, arXiv:1904.06571 (2019)](https://arxiv.org/abs/1904.06571). [Original conditional argument](https://github.com/555tery/quandle-orbit-series/issues/55#issuecomment-7162112516): the surjective biquandle map from a lifted free quandle onto P splits by projectivity. Applying the associated-quandle functor makes Q(P) a retract, hence a subquandle, of a free quandle. The published subquandle theorem yields freeness. D because this is an immediate internal application of the lift Q-31, whose proof status is not upgraded here. No claim that projectivity alone or the published subquandle theorem establishes the lifting lemma.

## Outcome after pass 9

Seven fresh C rows: Q-38 C→S; Q-15, Q-20, Q-50, Q-51 C→B; Q-09, Q-19 C→D. Cumulative 86 distinct detailed comparisons and one screening record (including explicit internal/elementary deductions, not 86 exhaustive literature reviews). All IDs, statements, evidence statuses and proof links retained; Q-38 is a provisional novelty assessment, not an independently certified solution. Category files moved without duplicating canonical rows.


## Pass 10 — forcing congruences, homogeneous quandles and homological reductions (2026-12-11)

Seven fresh C rows and one previously retained C row assessed. This pass resolves the specific mathematical objection raised in pass 3, not the general forcing-survival problem.

### Q-46 — B (pass 10; revisit of pass 3)

Comparison: [Bonatto–Stanovský, Commutator theory for racks and quandles (2021)](https://arxiv.org/abs/1902.08980), standard normal-subgroup orbit congruences and translation equivariance. Re-read the full [original argument](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211523690). The pass-3 objection about two unrelated transitive normal subgroups of a permutation group does not apply to a connected quandle: its translations are indexed equivariantly by the points. Indeed if N≤Inn(Q) is transitive, for any x,y there is n∈N with nx=y, so L_y=nL_x n^−1. For normal N this implies L_y L_x^−1∈N. Thus Dis(Q)≤N. Conversely Dis(Q) is transitive because G=Dis(Q)⟨L_o⟩ and L_o fixes o. Connectedness also yields Dis(Q)=G′: translations conjugate in G, and the quotient by their differences is cyclic. The orbit relation of normal N is a congruence by equivariance; its quotient enforces all the marked translation discrepancies that normally generate N. A surjective quandle map satisfying those identities induces an inner-group homomorphism killing N and hence factors through this orbit quotient. These prove the exact universal property and collapse criterion, without requiring equality between N and the kernel of the induced action. Identifying the two generating translations gives a cyclic quotient, proving the two-generator clause; a nontrivial orbit relation in a simple quandle must be universal. The full elementary implication is established; revise C→B and explicitly retract the pass-3 objection in this specific setting. The choice of noncollapsing forcing identities in an infinite construction remains unresolved.

### Q-27 — B (pass 10)

Comparison: [Cedó et al., On various types of nilpotency of the structure monoid and group of a set-theoretic solution of the Yang–Baxter equation (2022)](https://www.sciencedirect.com/science/article/pii/S0022404922001906), indexed excerpt identifying the socle with the joint action kernel; [Tsang, arXiv:2603.17276](https://arxiv.org/abs/2603.17276) for the rigid-brace application. Write the additive group multiplicatively. The first coordinates of the canonical solution and its inverse are λ_a(b)=a^−1(a∘b) and λ^op_a(b)=(a∘b)a^−1. Both are multiplicative-action homomorphisms, with joint kernel Soc(A). A solution automorphism f conjugates both action families, hence, by joint faithfulness for Soc(A)=1, preserves the circle product; the additive product follows from a·b=a∘λ_a^−1(b). The converse follows directly from the solution formula. This proves the full reconstruction criterion, not merely the rigidity of the Tsang examples. [Recorded proof](https://github.com/555tery/quandle-orbit-series/issues/11#issuecomment-7132110987). B, not an earlier verbatim attribution.

### Q-44 — B (pass 10)

Comparison: classical homogeneous quandle representation (Joyce; see [A homogeneous presentation of symmetric quandles, 2022](https://www.sciencedirect.com/science/article/abs/pii/S0022404922001633)) and the universal property of a presentation. In the [recorded Guba-prefix argument](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211433735), the relators fix the two generating points, hence act trivially on the entire quandle. The resulting G_i action is transitive since the point relation puts both generators in the same orbit; the orbit is closed under translations and inverse translations by equivariance. Its marked stabilizer contains ⟨a⟩. Conversely the coset model G_i/⟨a⟩ satisfies every relator and the marked point relation because X_2 b X_2^−1=a. The natural maps in both directions agree with the generators and are inverse. The argument works with any number of relators. The coset model is singleton iff G_i=⟨a⟩, equivalent to cyclicity because b is conjugate to a. B; no survival theorem.

### Q-47 — B (pass 10)

Comparison: [Eisermann, Quandle coverings and their Galois correspondence, Fund. Math. 225 (2014), 103–167](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/225/0/88456/quandle-coverings-and-their-galois-correspondence), Theorem 9.9 as identified in the repository; Hopf formula and the universal central extension of a perfect group (Weibel, Introduction to Homological Algebra, §§6.8–6.9). For the homogeneous model Q-44, the adjoint group is generated by its two marked symbols. The point relation imposes R_2 and the relators N act trivially, so their lifts centralize all adjoint generators. Conversely the map g⟨a⟩↦gag^−1 in F/([F,N]⟪R_2⟫) is well-defined and gives the inverse on generators. In F/[F,N], R_2 is central and its nonzero primitive abelianization vector ensures ⟨R_2⟩ intersects the derived subgroup trivially. Thus Adj(Q)′=F′/[F,N], mapping onto perfect G with kernel H_2(G;Z). Eisermann identifies H_2^Q with the abelianization of the marked stabilizer in Adj(Q)′; that stabilizer is the inverse image of ⟨a⟩ and is already abelian, being a central extension of a cyclic group. The resulting exact sequence is precisely the indexed one. The loop aR_3 has degree zero and projects to a; equivalently aR_3R_2 has zero exponent vector in F/[F,N]. As a normally generates G, the loop class is nonzero iff G is nontrivial (a singleton has zero second quandle homology). This is a complete direct application of the established covering/homology theorems with the specific presentation calculation. [Proof](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211579228). B; the loop is not a proof of its own nonvanishing.

### Q-48 — D (pass 10)

Internal dependency: Q-47 and [corrected exponent-coordinate argument](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211619494). The preimage of ⟨a⟩ in F/[F,N_i] is abelian and generated by a,R_2,...,R_i. The exponent vectors of R_2,R_3 form an integral basis of Z²; elimination yields precisely the indexed generators z_0,z_j of the zero-exponent subgroup. A relation between them is equivalent to a pure-a identity expressed as a product of conjugates of relators, with the corresponding signed counts: any factor in [F,N_i] expands into such conjugates with zero net counts, and conversely every such identity gives a relation. Setting z_0↦1 reduces the character existence question to the stated i−3 variables. Inconsistency over F_p has a certificate of at most i−2 equations by rank of the augmented matrix. The universal coefficient theorem identifies these characters with second cocycle classes since H_1^Q is free. D for the explicit coordinate reduction of Q-47, not a proof of consistency or a bound on lengths of identities.

### Q-49 — B (pass 10)

Comparison: standard Alexander-quandle module presentations; [Computations of quandle 2-cocycle knot invariants without explicit 2-cocycles (2017)](https://pmc.ncbi.nlm.nih.gov/articles/PMC8023396/) for the classical affine construction. The [rank-two calculation](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211811497) is direct: in the left affine convention u▷v=(1−t)u+tv, translate the first marked point to 0 and write the other as v. The positive word X_2 acts as t^L times the input plus (1−t)S(t)v. The point relation is therefore exactly P(t)v=0. Since the word begins in b and ends in a (with the stated order of composition), P(0)=P(1)=1 and P is monic of degree L. Thus t and 1−t are units, and the quotient ring is free abelian of rank L. The translations by (1−t)t^j generate its additive group and prove connectedness and generation by 0,1. Every marked affine target factors uniquely by the cyclic-module evaluation 1↦v. B for the direct affine linearization, not for any rank-three or perfect-limit nontriviality theorem.

### Q-52 — B (pass 10)

Comparison: [Joyce, Simple quandles (1982)](https://www.sciencedirect.com/science/article/pii/0021869382903052), the classical simplicity of nontrivial conjugacy classes in simple groups, and the standard word-problem algorithm for recursively presented simple groups (see [Finiteness conditions and the word problem](https://www.cambridge.org/core/books/abs/groups-st-andrews-1981/finiteness-conditions-and-the-word-problem/536E27243C4C03BAB15AFA2AB5CC6E1A)). A nonidentity conjugacy class normally generates the simple group and has faithful conjugation action because its centralizer is the centre. If a finite list from the class generates the group, translations by that list generate the conjugacy orbit, hence the quandle. A quotient induces a surjection on inner groups: either the inner image is trivial, giving a singleton connected quotient, or the map is injective, and faithfulness forces the quandle quotient injective. For a fixed recursively presented simple group, dovetail a proof that a word equals 1 with a proof that adding it as a relator kills a fixed nonidentity element; simplicity ensures exactly one search terminates. Alternatively use the recorded almost-cyclic conjugacy algorithm with the fixed order of the conjugate generator as a nonuniform parameter. Shortlex minimal conjugators are then found by a finite search with decidable equality of conjugates, and operations are effective by conjugation and renormalization. [Repository source](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211860247). B; no effective survival of the specific Guba chain is established.

### Q-16 — C (pass 10)

Comparison: standard canonical normal-closure chain characterization of subnormal defect (already used in G-02); [BCNW, Quandles with orbit series conditions](https://arxiv.org/abs/2004.10227); the [original proof and earlier Engel-literature search](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7132243896). The main equality follows directly: N_0=⟨x^G⟩, N_(j+1)=⟨x^(N_j)⟩, and the j-th principal orbit term for j≥1 is x^(N_(j−1)). Since x is a nonidentity involution, the term is singleton iff N_j=⟨x⟩. Iterated normal closures reach the subgroup no later than any subnormal chain, giving the minimum defect. The recorded example of arbitrarily high nilpotence class and constant depth addresses the nilpotence-class claim. However the compound row also says that non-nilpotence alone does not force large orbit depth. In the finite setting non-nilpotence of N_0 actually precludes finite subnormal defect: a subnormal cyclic subgroup of a finite group lies in its Fitting subgroup, and normal generation would then force N_0 nilpotent. Thus the non-nilpotence clause needs a scope qualification or correction; it is not justified by the cited high-class finite example. Retain C and flag the exact issue; the valid defect equality is not disputed. No silent alteration of the mathematical statement.

## Outcome after pass 10

Seven fresh rows: five C→B (Q-27, Q-44, Q-47, Q-49, Q-52), one C→D (Q-48), one retained C (Q-16). One earlier C row Q-46 revisited and moved to B. Cumulative 93 distinct detailed comparisons and one screening record, plus the revisit. No new S assignment. No independent proof certification; targeted source excerpts and explicit deductions only. The scope concern in Q-16 is recorded rather than silently corrected.


## Pass 11 — unrestricted residual finiteness, free-object dependencies and matrix quandles (2026-12-11)

Five fresh C entries and three previously compared C entries reviewed. One substantive provisional S assignment, two direct deductions, three internal consequences, two retained C. No proof-status upgrades.

### Q-21 — S (pass 11; revisit of pass 1)

Comparison: [Jespers–Letourmy–Properzi–Trombetti–Van Antwerpen, arXiv:2606.27056 (June 2026)](https://arxiv.org/abs/2606.27056), [available full-text copy, introduction and §5.1](https://www.researchgate.net/publication/408106281_Free_Skew_Braces_and_Free_Solutions_of_the_Yang--Baxter_Equation). The introduction explicitly raises residual finiteness of unrestricted free skew braces; §5.1 and Theorem 5.4 concern the right-nilpotent variety. The [later abstract](https://properzi.github.io/publication/free/) still limits its construction to right-nilpotent free objects. [Al-Kaabi–Ebrahimi-Fard–Manchon, Free post-groups (2024), Theorem 12](https://www.sciencedirect.com/science/article/pii/S0393044024000305) provides earlier extension from diagonal left-regular magmas to free group models, not the full finite-table separation argument. No exact unrestricted residual-finiteness theorem identified in the inspected sources. The full latest revision of the Jespers paper could not be fetched in this pass.

Re-read [the recorded argument, §§C–E](https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7163368017). Given a nonidentity additive reduced word in the free-table brace, use the finite completion lemma Q-20 to preserve the finitely many distinct basis symbols and their defining histories. The induced map to the brace of the finite table sends this word to a nonidentity free-group word. In this latter brace let H be its finitely generated free additive group, G its multiplicative group, π:G→H the bijective cocycle, and P the finite permutation image of the action Λ. For N=ker Λ, J=π(N) is a finite-index additive subgroup: π(Ng)=Jπ(g). Given the word w to separate, choose a finite-index characteristic subgroup K of H contained in J and avoiding w. This is possible by residual finiteness of free groups and the finiteness of the set of subgroups of any fixed bounded index in a finitely generated group. In the regular group of pairs (π(g),Λ_g)≤H⋊P, projection to (H/K)⋊P remains regular: transitivity follows from surjectivity of π, and any pair stabilizing K has π(g)∈K⊆J, so g∈N and its projected action part is trivial. Thus its induced brace is finite and separates w. Restrict the separating brace maps to the explicit free strong biquandle model. Hopficity of finitely generated free objects and detection of failed identities by finite objects then follow by standard finite-target arguments.

The unmatched scope is residual finiteness in the unrestricted variety and for free strong biquandles, not the classical free-group separation argument, the known restricted right-nilpotent theorem or the general Hopficity implication. Promote provisionally to S. This argument depends essentially on the unrestricted free-table realization in Q-04/#64; its separate proof and nearest prior-art questions remain open to external review. Neither residual finiteness of arbitrary skew braces nor residual finiteness of arbitrary YBE solutions is claimed. No independent proof certification.

### Q-08 — B (pass 11)

Comparison: classical unitriangular central series and [BCNW, Quandles with orbit series conditions (2020/2021)](https://www.sciencedirect.com/science/article/pii/S0021869320304932), with [the elementary matrix argument](https://github.com/555tery/quandle-orbit-series/issues/3#issuecomment-7129937306). Over the prime field the adjacent coefficient-one transvections generate UT_(m+1). The conjugate of I+E_(i,i+1) has rank-one perturbation uv^T with u_i=v_(i+1)=1 and free coordinates in rows <i and columns >i+1; the corresponding column of a unitriangular matrix and row of its inverse can be assigned independently using disjoint left and right blocks. This gives p^(m−1) elements. Two perturbations from the same rectangle have zero product in both orders, so each conjugacy class is a trivial subquandle. Distinct classes are distinguished in the abelianization and are the global inner orbits. Conjugation on their generating union has kernel Z(G). The classical central series of UT has class m (see also [Bier, unitriangular group background](https://research.polsl.pl/en/publications/verbal-subgroups-in-the-group-of-triangular-matrices-over-field-o/)); hence G/Z(G) has class m−1 and the reductivity index is m by the BCNW translation/nilpotence relation. The classes are nonsingletons for m≥2, giving local and orbit indices 2; in characteristic 2 the transvections are involutions. The full calculation is a direct matrix/group-theoretic deduction. B rather than a claim of prior verbatim publication.

### Q-11 — D (pass 11)

Internal dependency: Q-08 and the standard upper central series of the unitriangular group, as calculated in the [same proof](https://github.com/555tery/quandle-orbit-series/issues/3#issuecomment-7129937306). For a conjugation quandle whose carrier generates G, equality of translations is equality modulo Z(G). Repeat on the image in G/Z(G), whose carrier still generates, to identify the r-th retraction with the image in G/Z_r(G). In UT_(m+1) the discarded entries have superdiagonal distance at least m+1−r. For the i-th rectangle the individually recoverable visible u,v coordinates therefore number min(i−1,m−r−1) and min(m−i,m−r−1), respectively. Any invisible coordinate is too distant to contribute to a visible product entry. The surviving adjacent entries distinguish classes for r<m. Sum their p-powers; at r=m the quotient is trivial. For the rack-type solution the other component is the identity so the retraction relation is the same. This is an explicit internal refinement of Q-08; D rather than a second independent discovery. Prime-field and rack-solution scope retained.

### Q-29 — B (pass 11)

Comparison: the classical restricted wreath-product description of C_2 wr C_2^m and the BCNW reductivity relation above. In the [recorded construction](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7184606635), R=F_2[t_1,...,t_m]/(t_i²) identifies with F_2[C_2^m] via the basis generators 1+t_i. The augmentation ideal J is generated by the t_i. The additive module is abelian, and commuting it with a scalar 1+t_i multiplies by t_i, so γ_(r+1)=J^r. Its fixed translation subspace is the annihilator of J, namely the span of t_1...t_m=J^m. A nonidentity scalar does not commute with the translation 1, proving that there is no further centre. Conjugates of (1,1) are translations; conjugates of (0,1+t_i) have translation entries in t_i R, and the commutator of two such elements is zero since t_i²=0. These classes generate the group, are nonsingleton trivial inner orbits, and yield (2,2,m+1) since the quotient by the centre has class m. B for the explicit elementary application, not for the unrestricted BCNW negative answers.

### Q-31 — D (pass 11)

Internal dependency: Q-18, the [earlier lifted-free-quandle construction](https://github.com/555tery/quandle-orbit-series/issues/55#issuecomment-7161991049), and BNS's structure identity. For Y the underlying set of a strong biquandle, each β_y permutes Y and induces an automorphism of FQ(Y). Evaluation p intertwines the lifted permutation with β_y. The structure identity lifts because the induced automorphisms agree on free generators. The diagonal is bijective: for v∈FQ(Y), let b=d^−1(p(v)), where d(y)=β_y(y); the unique antecedent is hat(β_b)^−1(v). Thus the lift projects surjectively as a biquandle. This is the general lifting mechanism underlying the earlier Q-18 proof (whose final version uses the invariant subset S). For finite nonempty generators the free biquandle is countable by finite term syntax, and the map to the integer constant-action biquandle is onto by iterating the shift and its inverse. Its associated trivial quandle is infinite, so the free associated quandle of Q-18 cannot have finite rank. D for the supporting construction and rank consequence, without upgrading the external priority status of Q-18.

### Q-39 — D (pass 11; revisit of pass 1)

Comparison: the [recorded shorter route](https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7164913604), [Bardakov–Gubarev (2022), Proposition 3.14](https://doi.org/10.1016/j.jalgebra.2021.12.036), [Gao–Guo–Liu–Zhu (2022), explicit free Rota–Baxter group model](https://arxiv.org/abs/2209.04922), and Jespers et al.'s generic free structure-brace theorem. The free structure-brace property follows by the two universal properties: maps of free biquandle generators into any brace extend uniquely to brace homomorphisms from the structure brace. The canonical map is injective by Q-18 since the additive group of the structure brace is the associated group of the derived free quandle, which embeds into its free group by the conjugation model. The cited free-brace embedding into a free Rota–Baxter group and its explicit word model give the second word-problem route. D because the substantive injectivity step is an internal application of Q-18 and the rest uses existing constructions, not because an identical earlier biquandle word-problem theorem was found. The exact primary-source theorem numbers are from the earlier repository source audit; this pass reconfirmed the bibliographic and abstract scope, not every page. This route does not establish priority of Q-04 or Q-18.

### Q-18 — C (pass 11; revisit of pass 2)

Re-read the [final independent proof](https://github.com/555tery/quandle-orbit-series/issues/55#issuecomment-7187797953). The induced permutations of S=G_beta X give a biquandle structure on FQ(S) by the same lift as Q-31. The diagonal preimage is forced by the evaluation map and the target diagonal permutation. Freeness of FB(X) gives a section, and equivariance makes its value at each s=g(x) exactly the free generator [s]. The two compositions fix the respective generating sets, so the maps are mutually inverse. No assumption that the proposed basis is already free is needed. Comparison: [BNS 2019 preprint](https://arxiv.org/abs/1908.08301), [published 2022 version](https://www.sciencedirect.com/science/article/abs/pii/S0022404921002772), and [Ishikawa 2020](https://doi.org/10.1142/S0129167X20500159). The recorded preprint question after Proposition 4.24 is a strong positive novelty lead, but this pass could not retrieve the final BNS full text or Ishikawa's construction. The latter's adjunction alone does not establish the free associated-quandle theorem. Retain C under the closest-source rule rather than claiming priority from the preprint alone. The mathematical argument is not downgraded.

### Q-22 — C (pass 11)

Comparison: [Al-Kaabi–Ebrahimi-Fard–Manchon (2024)](https://www.sciencedirect.com/science/article/pii/S0393044024000305), the right-nilpotent free models of Jespers et al., and [Di Matteo–Ferrara, Finite-index Problems in Skew Braces, July 2026](https://arxiv.org/abs/2607.20222) as a related fixed-point lead. In the [forest proof](https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7164086376), every fresh-table operation introduces a new vertex connected by one edge to an old one. The resulting completed graph is a forest with one original generator per component. Since each label has exactly one incoming and outgoing edge at every vertex, reduced nonidentity words cannot fix vertices. This gives S≅G×X, no nonidentity basis-permuting action fixes a nonempty reduced additive word, and the free-product description follows by the equivariant free-basis correspondence. The earlier post-group extension theorem is explicitly credited; the unrestricted fixed-point-free structural conclusion is stronger than freeness of the two group laws alone. However, the nearest fixed-point literature and unrestricted free-table construction still need precise full-text comparison. Retain C as a distinct substantial candidate, not merely D or S based on terminology or a negative search.

## Outcome after pass 11

Five fresh rows: Q-08 and Q-29 C→B; Q-11 and Q-31 C→D; Q-22 retained C. Three revisits: Q-21 C→S, Q-39 C→D, Q-18 retained C. Net six C transfers. Cumulative 98 distinct detailed comparisons and one screening record, with revisits counted separately. Full statements and evidence labels retained; no independent proof or priority certification.


## Pass 12 — partial biquandles and profinite orbit depth (2026-12-11)

Seven fresh C rows and one previously retained C row assessed. One C→S, two C→B, three C→D, two retained C. Primary-source checks include the page images of the 2011 Fenn and 2014 FIKM preprints and Nikolov–Segal's precise relative commutator theorem. No independent proof-status upgrades.

### Q-40 — S (pass 12)

Comparison: [Fenn–Ilyutko–Kauffman–Manturov, Unsolved Problems in Virtual Knot Theory and Combinatorial Knot Theory (2014), Problem 28, arXiv:1409.2823v1 p.31](https://arxiv.org/abs/1409.2823), corresponding to published p.34; [Fenn, Tackling the Trefoils (2011 preprint), pp.9–11](https://arxiv.org/abs/1110.0582); [Palmgren–Vickers, Partial Horn Logic and Cartesian Categories (2007)](https://doi.org/10.1016/j.apal.2006.10.001). Inspected the original problem and Fenn's B1–B3 axioms on the page images. The problem suggests nonexistence but does not specify morphisms. The general partial-Horn free-model theorem is established prior art and may give abstract existence after an appropriate encoding; no claim of novelty for that theorem. The exact explicit kink-permutation model, adjunction and injective total-completion map were not located in the inspected sources or targeted searches.

Direct check of the [recorded construction](https://github.com/555tery/quandle-orbit-series/issues/66#issuecomment-7181575168): the minimal partial switch S=id on D={(a,k(a)):a∈A} has sideways map F(a,a)=(k(a),k(a)), a bijection of the diagonal. Both partial braid composites have the same domain {(a,k(a),k²(a))} and act identically. Each morphism preserving defined switch values preserves the kink because B1 makes the fixed pair with prescribed first coordinate unique; conversely a kink-equivariant map from this minimal object into a target preserves every defined crossing. Thus the minimal construction is a fully faithful left adjoint to the kink-permutation functor. The free permutation set on X is X×Z, so maps extend uniquely by (x,n)↦k_B^n(f(x)). The total switch (a,b)↦(k⁻¹(b),k(a)) satisfies the braid identity and restricts to the minimal switch. The universal total completion is FB(X) by the two universal properties, and the total permutation-switch model on X×Z separates all of the canonical kink iterates, proving injectivity. This is a complete explicit answer in the stated ordinary domain-preserving morphism category; it is not a theorem about all possible morphism conventions or about total embeddability of every partial biquandle. Promote the concrete model and completion theorem provisionally to S. The final 2012 journal wording and exhaustive subsequent literature remain unchecked.

### Q-54 — B (pass 12; revisit of pass 4)

Comparison: [Nikolov–Segal, Generators and commutators in finite groups; abstract quotients of compact groups, Invent. Math. 190 (2012), 513–602, Theorem 1.3](https://arxiv.org/abs/1102.3037), v6 pp.2–3 inspected on the page image, and [Byard–Cai–Jones–Vuong–Yetter, On Profinite Quandles (2024)](https://arxiv.org/abs/2406.15387). The latter concerns profinite and algebraic connectedness; the following is a direct implication of the relative commutator theorem, not an earlier verbatim attribution.

Resolve the pass-4 concern using the [full original proof](https://github.com/555tery/quandle-orbit-series/issues/1#issuecomment-7328986119). Each finite inner group G_i is a quotient of the topologically d-generated prosoluble inverse limit, so is soluble and d(G_i)≤d. Put H_i=G_i′ and t_i=L_(x_i). All translations are conjugate, so G_i=H_i⟨t_i⟩ and H_i acts transitively since t_i fixes x_i. The quotient by [H_i,G_i] has central commutator subgroup and cyclic abelianization, hence is abelian (every element is a power of one element times a central element); therefore [H_i,G_i]=H_i. Solubility gives (G_i)_0=G_i in the notation of Nikolov–Segal. Their Theorem 1.3 applies to the symmetric set {t_i,t_i⁻¹}, of size at most two, and gives a uniform product bound of at most 2 max_(r≤2,d′≤d) f_2(r,d′) relative commutators. Every [h,t_i^±1]=h⁻¹t_i^∓1 h t_i^±1 is a product of two translations or inverses, by translation equivariance, so these factors give uniformly bounded translation-word length. To lift the bound, take the finite union of compact images of Q^m under all sign-words of length m up to the bound, evaluated at x. The projection of this compact orbit ball onto each finite Q_i is full: each translation label lifts independently by surjectivity. A closed subset with full projections in the directed inverse limit is the whole space. This proves ordinary connectedness and the bound, with no assertion that arbitrary finitely generated profinite inner groups suffice. Hence C→B and the earlier objection is resolved. No reliance on a formalization or its reported verification.

### Q-45 — B (pass 12)

Comparison: classical homogeneous quandle construction and [Ikenaga, Almost cyclic groups (2005)](https://arxiv.org/abs/math/0511400), whose solvable case is cyclic. In the [recorded local criterion](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211467276), equality on a quandle generating set is equality of automorphisms. Let T be the conjugacy-invariant, inverse-closed set of powers of translations. The test T L_o⊆T transports by conjugation to T L_z⊆T for every z by connectedness; inverse closure and conjugation also give T L_z⁻¹⊆T. Thus T=Inn(Q). If the marked stabilizer is cyclic generated by L_o, all elements with fixed points are exactly T, giving the fixed-point version. For the reverse existence implication, an almost cyclic witness G gives G/⟨a⟩ with the usual conjugation coset operation; its inner group is the action quotient of G, is generated by finitely many translations, and the marked coset together with their labels generates the quandle. It is nonsingleton because G is noncyclic. A finite almost cyclic group must be cyclic: if C is the distinguished cyclic subgroup, at most [G:C] conjugates cover at most 1+[G:C](|C|−1) elements, fewer than |G| when C is proper. Therefore any finite connected quotient quandle has cyclic inner group and is singleton. For distinct x,y the permutation L_y⁻¹L_x belongs to T, so has a fixed point t; the two translations collide at t, and conjugation by inner elements carries this collision to any point. Hence the quandle is not Latin. These elementary deductions give the whole row. B, not an independent construction of an almost cyclic witness or survival of the Guba chain.

### Q-07 — D (pass 12)

Internal dependency: Q-01 and standard compact inverse-limit arguments; compare [Byard et al. (2024), §6](https://arxiv.org/html/2406.15387v2#S6). For every finite quotient q and each n, q(C_n(x)) is exactly the finite principal orbit term, by induction using word lifting and the fact that closure does not alter a finite image. Closed sets are determined by these images, proving equality of stabilization depths (interpreting unbounded finite depths as ω, or infinity if only finite indices are counted). For a finite quotient q:Q→F, compactness permits one finite base quotient v:B→B_0 separating b from the finitely many compact images π(q⁻¹(z)) with z outside q(π⁻¹(b)); take a common refinement of the separating quotients. The fibre over v(b) of im(q,vπ)→B_0 is then isomorphic to q(π⁻¹(b)). Apply Q-01 and project onto F, then take the supremum. At ω, compactness gives q(∩ C_n)=∩q(C_n), the stabilized connected finite term, so the closed orbit of x in C_ω has exactly the same images and is C_ω. Alex(Z_2,−1) has C_n(x)=x+2^n Z_2, giving exact ω stabilization. This is the direct internal extension of Q-01 with the elementary compactness/limit argument (compare U-20261211-01). D for the combined row, not a reconstruction theorem or a claim that the terminal pieces are algebraically connected. [Proof and ω statement](https://github.com/555tery/quandle-orbit-series/issues/1).

### Q-17 — D (pass 12)

Internal dependency: Q-10, the exact Pell matrix calculation, and its valuation argument, as recorded in [the restricted optimality proof](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7184855518). Each strict principal orbit step after the first halves the size at least: the preceding inner group acts transitively on the current orbit and permutes its own inner orbits, which therefore all have equal cardinality. This gives the global lower bound 2^(j−1)+1; the upper bound is exactly Q-10 at n=2P_(j−1). In the larger stipulated family, write n=max{d:J^d≠0}; choose n elements with nonzero product. Their square-free monomials are linearly independent: from a relation choose a nonzero term with a minimal support under inclusion and multiply by the complementary product; all other terms vanish, leaving the full nonzero product. Thus the original square-free coefficient ring embeds, and so does its full matrix quandle. The upper valuation argument of Q-10 uses only the ideal power filtration and square-zero elements of J, and gives the same cutoff 2P_r>n. The embedded model gives the matching lower depth and size; the minimum over n at least 2P_(j−1) is attained at that threshold. The triple-log size asymptotic follows by taking logarithms of Q-10's size and Pell growth. D as a quantitative refinement using the earlier construction and valuation proof; the exact restricted optimality remains recorded in full and is not deemed an earlier external theorem. No global optimum or new independent proof of Q-10 claimed.

### Q-23 — D (pass 12)

Internal consolidation: Q-40 and Q-41 and the [resolution of the alternative interpretations](https://github.com/555tery/quandle-orbit-series/issues/66#issuecomment-7182056715). A free object with domain-reflecting maps cannot send its marked generator to both identity-kink and nonfixed-kink minimal targets, since diagonal definedness would be both required and forbidden. For injective maps the same targets force incompatible periods even under injective assignments of generators; use enough disjoint copies if necessary. A finite source cannot map a fixed marked kink cycle into targets of arbitrarily large finite kink period. Positive specified crossings are the general partial-Horn free-model construction (Palmgren–Vickers 2007), or the generated subobject of the product of realizing models. The doubles-only conclusions are already the specific content of Q-41. D for the consolidation, not a separate count of discoveries or an assertion that the historical problem chose these stronger morphism classes. No claim concerning arbitrary negative presentations.

### Q-41 — C (pass 12)

Comparison: Fenn 2011 preprint p.11 and FIKM 2014 preprint pp.17,21 inspected on page images. The [repository proof](https://github.com/555tery/quandle-orbit-series/issues/66#issuecomment-7181986022) distinguishes the two printed double constructions. Coordinatewise maps give the free double immediately by the universal property of a free quandle on two coordinates per generator. The arbitrary-map obstruction uses morphisms into trivial doubles to force exactly one generator and a connected source, then a two-orbit target to forbid assignments whose two coordinates are in different orbits. This is not implied by the coordinatewise calculation. The concrete S_3 conjugation calculation distinguishes the printed 2014 formula from the 2011 same-domain switch; it does not refute conventions allowing a bijection between distinct partial domains. No exact external theorem found in the limited search, but the final 2012 journal version and possible alternative conventions remain important prior-art and scope blockers. Retain C for this composite statement rather than count it as S merely on the strength of the source discrepancy. The elementary positive coordinatewise part is known in principle.

### Q-28 — C (pass 12)

Comparison: Q-02 and [the November 24 repository re-audit](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7131949393), which credits the NTT group normal forms and commutator identities. The exact filtration and orbit-size formula are more precise than the unboundedness statement of Q-02. The earlier re-audit explicitly leaves the optional local-finiteness corollary's uniform bounds incompletely checked. No fresh full-text comparison of NTT and exact orbit-depth literature was conducted for this row. Retain C, neither treating the exact quantitative result as a duplicate of the qualitative Q-02 nor promoting to S. This is a source-screening record, not an additional detailed literature comparison.

## Outcome after pass 12

Seven fresh C rows: Q-40→S, Q-45→B, Q-07/Q-17/Q-23→D, Q-41/Q-28 retained C (Q-28 screening only). Revisit Q-54→B. Net six C transfers. Cumulative 104 distinct detailed comparisons and two screening records; revisits counted separately. No independent certification, all statements and evidence labels retained.


## Pass 13 — flat groups, Engel bounds and scalar-affine realizations (2026-12-11)

Six fresh C rows and one previously retained C row assessed. All six fresh rows have complete direct deductions; the two-generator nilpotence candidate remains C.

### G-04 — B (pass 13)

Comparison: elementary abelian derived factors and the Engel identity. In the [recorded argument](https://github.com/555tery/quandle-orbit-series/issues/7#issuecomment-7129939868), D_1 lies in G′. In G′/G″ let Δ be conjugation by x minus identity. The image of D_1 is additively generated by images of [g,x]; the left n-Engel identity annihilates each by Δ^(n−1), so D_n≤G″. For each later derived factor G^(j)/G^(j+1), the same Engel hypothesis gives Δ^n=0, hence n more steps descend one derived term. Induction gives D_(n(d−1))≤G^(d)=1. This is the entire stated bound by elementary factor induction, not a claim that the exact numerical expression has appeared verbatim or is optimal. B.

### G-16 — B (pass 13)

Comparison: [Gonçalves–Nasybullov, arXiv:1705.06842v1, p.17, Example 2 and equation (11)](https://arxiv.org/abs/1705.06842), original page image inspected. The authors' printed preceding attempted answer to Problem 7 has a questionable finite-group computation; the deduction here instead uses their explicit rational-function affine group. With K=Q(t) and U the units regular at 1 with value 1, use matrices M(a,u) with top row (1,a), bottom row (0,u). The published commutator formula gives translations (u−1)b+(1−v)a when the second element is M(a,u). Thus ambient commutator images are K if u≠1, or a times the ideal of rational functions vanishing at 1 if u=1. The subgroup N given by u∈⟨t⟩ is normal, as the inverse image of a subgroup of the abelian scalar quotient. For h=M(1,1)∈N the restricted translations are {1−t^k:k∈Z}. Twice 1−t cannot occur, since t^k=2t−1 would force k=0 by valuation at t=0 and then fail. This proves the precise stronger h∈N claim directly from Example 2. B, not an earlier verbatim attribution of the corrected construction. [Source](https://github.com/555tery/quandle-orbit-series/issues/40#issuecomment-7193945486). The journal version of the earlier finite calculation was not checked.

### G-17 — B (pass 13)

Comparison: [Nicotera, Archiv der Mathematik 123 (2024), 225–232, Theorem 1.2 and §2](https://link.springer.com/article/10.1007/s00013-024-02025-6), full publisher text inspected. The group in the indexed statement is exactly her family at p=3,n=2 (up to inversion of the cyclic action generator). Therefore the all-automorphism subgroup property is established. In the [recorded example](https://github.com/555tery/quandle-orbit-series/issues/41#issuecomment-7193275412), send a↦ay, b↦1, y↦y with yay⁻¹=a⁴. The relations are preserved: (ay)^3=a³, (ay)^9=1, and y(ay)y⁻¹=a⁴y=(ay)^4. For g=a^i b^j y^k the difference g⁻¹θ(g) has normal form a^(3 binom(i,2)) b^(−4^(−k)j) y^i; this follows from 4^r=1+3r modulo 9. The three possible residues of i modulo 3 produce the cosets ⟨b⟩, ⟨b⟩y, ⟨b⟩a³y². Hence y is in the image but y² is not. B as a direct specialization of the published group family with explicit elementary bad endomorphism, not a minimal-order assertion or claim that Nicotera stated this precise combined example.

### G-22 — B (pass 13)

Comparison: [Juri­aans–Raphael, A new characterization of groups with central chief factors, Algebra Discrete Math. 2009, no.3, 62–68, Theorems 1 and 4](https://www.mathnet.ru/eng/adm134), full extracted text inspected. A flat group's conjugacy classes are cosets of its generated commutator subgroups, hence it has their (X) property; all chief factors are central, all finite quotients nilpotent, and finitely generated soluble quotients nilpotent. Since each G/γ_n is finitely generated nilpotent and residually finite, the finite residual is exactly γ_ω. Each γ_n of a finitely generated group is finitely normally generated by the appropriate simple commutators in a finite generating set (including inverses). Any nontrivial finitely normally generated normal subgroup N has a maximal proper G-invariant subgroup by Zorn, since a chain of proper invariant subgroups cannot contain all the finite normal generators in its union. The resulting chief factor is central, so [N,G] is proper in N. Apply to N=γ_n for strict descent. If all finite quotients have derived length at most d then G^(d)≤γ_ω, while G/G^(d) is finitely generated soluble flat and thus nilpotent of some class c. Therefore γ_(c+1)≤G^(d)≤γ_ω≤γ_(c+2) and strict descent forces γ_(c+1)=1. This proves all clauses of the [recorded result](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7136067146) directly from the cited theorem and elementary residual finiteness. B; no bound on the derived lengths of all finite flat quotients is asserted.

### G-23 — B (pass 13)

Comparison: Zelmanov's theorem on periodic compact groups (1992), with the finitely generated pro-p consequence stated in [On pro-p Cappitt groups with finite exponent (2024)](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.5802/crmath.562/); standard just-infinite pro-p group and abelian pro-p structure theory. In the [recorded argument](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7136189659), for noncentral x in an infinite just-infinite flat pro-p group P the commutator set D_x is a nontrivial closed normal subgroup (compact image and flatness), hence open. In any finite quotient F the centralizer of the image of x has cardinality [F:D_(xF)]≤[P:D_x] by the coset conjugacy-class formula. Thus all images of C_P(x) have uniformly bounded order, implying C_P(x) finite by separation. In particular every noncentral x is torsion. If P is nonabelian then its nontrivial closed Frattini subgroup is open, so P is topologically finitely generated. If the centre is trivial, periodicity contradicts infinitude by Zelmanov. If the centre is nontrivial it is open and infinite and, being a finitely generated abelian pro-p group, contains an infinite-order z. A noncentral torsion x then gives a noncentral infinite-order xz, contradiction. The abelian case is finitely generated since every nontrivial closed cyclic subgroup is open; the abelian pro-p structure theorem and just-infinitude give exactly Z_p. B for the direct deduction using the deep established torsion theorem, not a proof of the unrestricted discrete flat-group problem.

### G-30 — B (pass 13)

Comparison: standard affine semidirect-product multiplication, with the related earlier field-affine formula in [Gonçalves–Nasybullov (2017), Example 2](https://arxiv.org/abs/1705.06842). For x=(b,w), h=(a,v), in R^+⋊(1+J), the translation coordinate of x⁻¹h⁻¹xh is (wv)^−1((1−v)b+(w−1)a). Since multiplication by units preserves the ideal (1−v)R, and w↦1−w⁻¹ maps 1+J bijectively onto J, the set is exactly (v−1)R+aJ. Given a nontrivial finite abelian A, realize A as the additive group of a finite product R_0 of cyclic rings. In R=R_0[t]/(t^(r+1)), J=tR, choose h_0=(0,1+t) and h_i=(t^i,1) for 1≤i≤r. The first commutator image is tR and the successive ambient commutator images are t^(i+1)R. Thus each positive section t^iR/t^(i+1)R is the additive group of R_0. The tower in the original problem uses commutators with the ambient group, not commutators within the preceding translation subgroup. This fully reproduces the [indexed construction](https://github.com/555tery/quandle-orbit-series/issues/34#issuecomment-7182738044); B for elementary ring calculation, not A for the exact realization theorem or a classification of all sections.

### G-06 — C (pass 13; revisit of pass 4)

The [original reduction](https://github.com/555tery/quandle-orbit-series/issues/9#issuecomment-7145847161) uses the general argument now classified in G-22: if every finite two-generated flat group is metabelian, the derived-length bound forces every two-generated flat group to be nilpotent. The crucial input is G-08's exceptional finite two-generated 2-group argument, combined with Yadav's result in the other cases. The new comparison with Juri­aans–Raphael Theorem 4 confirms the soluble-to-nilpotent step, but does not establish that the exceptional finite-group lemma is correct or already known. Retain C; the exact infinite-group conclusion is not implied by the earlier finite GVZ nilpotence theorem alone. This is a dependency revisit, not a new complete prior-art review or proof audit of G-08.

## Outcome after pass 13

Six fresh C entries (G-04, G-16, G-17, G-22, G-23, G-30) moved to B; one retained C entry G-06 revisited. Cumulative 110 distinct detailed comparisons and two screening records. No new S assignment. No independent proof certification; exact rows and evidence statuses preserved. The primary-text comparison for Juri­aans–Raphael used the extracted PDF text; the page-image request redirected to the bibliographic record.
