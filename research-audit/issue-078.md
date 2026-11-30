# Issue #78: full-source candidate register

[Parent issue](https://github.com/555tery/quandle-orbit-series/issues/78) · [Curated results index](../RESULTS_INDEX.md)

Snapshot: 2026-11-30. All 57 comment bodies returned by the all-pages API were scanned, in returned order. This machine-generated register is a triage aid, **not a semantic full-text review or a catalogue of established theorems**. Excerpts are literal, shortened at the indicated ellipsis; they may describe proposals, already known literature, rejected arguments, or superseded assertions. The heading context and original comment are required for interpretation. Explicit proof blocks and fenced code are not reproduced. The selection is heuristic and can miss implicit results; absence of an excerpt is not evidence of absence of a theorem. A direct link in the curated index does not imply all claims in that comment have been indexed.

## 1. Research step 1 — exact signed-graph lifting criterion for dihedral extensions (k = 3)

[Comment 7218527206](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218527206) · 3399 UTF-16 code units · body checksum FNV-1a-32 `53abf633` · direct curated source: no.

- ¶3: **Proposition.** For $m\ge 2$, every progression-free subset $A\subseteq D_{2m}$ projects injectively to $S\subseteq D_m$, because the pair $u,u+m$ would itself yield the forbidden sequence $u,u+m,u$. Write the unique lift of $a\in S$ as $a+m\epsilon_a$, using representatives $0\le a<m$ and $\epsilon_a\in\mathbb F_2$.
- ¶6: **Corollary (cross-fiber obstruction).** If $m$ is even and both $b,b+m/2$ belong to $S$, then there can be no distinct $a,c\in S$ with $a+c=2b$ in $D_m$. Indeed the two middle points induce parallel edges with opposite labels. In particular, $$ \alpha_3(D_{2m})\le m/2+1\qquad (2\mid m). $$
- ¶7: **Relation to the integer problem.** For $N\ge 1$, embedding an integer interval of length $N$ into $D_{2N}$ creates no modular progressions that were not integer progressions, because $|a+c-2b|\le 2(N-1)<2N$. Therefore $r_3(N)\le\alpha_3(D_{2N})\le r_3(2N)$; the elementary upper bound above yields $r_3(N)\le N/2+1$ for even $N$. This is far weaker than known Roth-type asymptot […]
- ¶8: **Literature and next step.** [Elsholtz–Pach, Caps and progression-free sets in Z_m^n](https://doi.org/10.1007/s10623-020-00769-0) already uses fiber methods, with a proper-progression convention that differs for even modulus. [Erdős 142](https://www.erdosproblems.com/142) remains the target. Investigate whether signed-cycle obstructions across multiple successive dyadic extens […]

## 2. Research step 2 — focus on Erdős 142: lossless parity recursion and the dyadic obstruction

[Comment 7218590519](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218590519) · 3407 UTF-16 code units · body checksum FNV-1a-32 `a1a4f755` · direct curated source: no.

Sections: Exact recursion retaining all cross-orbit constraints · What must be proved to make this approach competitive · Next concrete target

- ¶4: Proposition: A is 3-AP-free iff X,Y are individually 3-AP-free and $$ (X\oplus X)\cap(2Y+1)=\varnothing,\qquad (Y\oplus Y)\cap(2X-1)=\varnothing. $$
- ¶6: Moreover, for an extremizer at scale 2^n, its parity sets X,Y each have size ≥(1-2e_n)r(2^{n-1}), since each has size ≤r(2^{n-1}) and their sizes sum to 2(1-e_n)r(2^{n-1}). Thus at almost all scales (in natural density for any fixed tolerance), there exist pairs of near-extremal AP-free sets satisfying both cross-sum disjointness constraints. A proof that such pairs cannot be n […]
- ¶7: A sufficient intermediate target for a Behrend-scale upper bound would be e_j≥c/√j on a suitably large set of scales (e.g. positive lower density). This yields r(N)≤N exp(-c'√log N) via telescoping and monotonicity of r. This target is NOT proved; even such an upper bound alone would not be an asymptotic equivalent. An averaged bound on the accumulated deficit is more plausible […]
- ¶9: Reference for the original problem and known bounds: https://www.erdosproblems.com/142 ; Behrend (1946), On sets of integers which contain no three terms in arithmetical progression. No improved asymptotic estimate, claim of originality, or Lean verification yet.

## 3. Research step 3 — unpadded Fourier density increment from odd dihedral quotients

[Comment 7218645075](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218645075) · 4716 UTF-16 code units · body checksum FNV-1a-32 `b92a0449` · direct curated source: no.

Sections: Spectral obstruction on the whole projection, not just the two fibers · Direct application to the original integer interval without doubling its size · Elementary density increment on an actual integer AP · Implication for further research

- ¶2: Focus: k=3 of Erdős 142. Let m≥3 be odd, and use the repeated-endpoint convention in this issue. CRT gives D_{2m} ≅ D_m × D_2, where D_2 is trivial. An admissible A⊆D_{2m} projects injectively to S=X⊔Y⊆Z/m, with X,Y the two lift-parity colors. For x,z∈S distinct, if (x+z)/2∈S then x,z must have opposite colors. Conversely this condition suffices for an admissible lift: same-col […]
- ¶4: The color constraint gives Λ(f,f,h)+Λ(g,g,h)=s/m, because only equal endpoints contribute. Fourier expansion yields $$ s/m=sq+\sum_{r\ne0}(\hat f(r)^2+\hat g(r)^2)\overline{\hat h(2r)}. $$ Let M=max_{r≠0}|\hat h(r)|. Parseval gives $$ sq-s/m\le M(s-q). $$ For nonempty admissible S and m≥3 we have s-q>0: otherwise each color has density 0 or 1, and a full color violates the prog […]
- ¶7: This supplies a classical Roth-scale density increment using the quandle projection. Iteration recovers an O(N/log log N) bound, not a competitive improvement over Kelley–Meka/Bloom–Sisask. To justify the iteration, if initial density s≫1/log log N, each step increases density by ≫s_j² so its reciprocal decreases by an absolute constant, while log N_{j+1}≥(1/2)log N_j−O(log(1/s […]
- ¶9: Sources: https://www.erdosproblems.com/142 ; https://doi.org/10.1007/s11139-025-01157-9 (sumsets and progression-free sets; relevant background, not the source of the argument above). No claim of originality or new best bound. No Lean verification.

## 4. Research step 4 — displacement-group obstruction and exact binary carry filtration

[Comment 7218712152](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218712152) · 4461 UTF-16 code units · body checksum FNV-1a-32 `735341d9` · direct curated source: no.

Sections: 1. Why direct homomorphic transfer to our unitriangular models cannot work at fixed exponent · 2. Exact carry automaton along the dyadic orbit filtration · 3. Quantitative obstruction to using only a bounded number of sign changes · 4. Next target

- ¶4: There is a stronger size obstruction for faithful transfers (including the repeated-endpoint convention): if f is injective on I_N={0,...,N-1}, and f(x)▷f(y)=f(z) implies x▷y=z for x,y,z∈I_N, the reflection R_{f(0)}(f(I_N)) intersects f(I_N) only at f(0). Since translations are bijective, |Q|≥2N−1 for any target quandle Q. This is sharp by reduction modulo 2N−1. Thus direct exa […]
- ¶8: For t=1, fixed binary Hamming weight suffices to exclude all carry paths having only one sign. But there are genuine APs within a fixed weight, e.g. 3,6,9. For any fixed t, there are sets of density ≥c_t/(log N)^{t(t+1)/2} avoiding all APs of fewer than t carry sign changes. Consequently a method that only rules out bounded-sign-change progressions cannot yield even the known e […]

## 5. Research step 5 — reflection-operator spectrum; limitation of the bipartite-lift approach

[Comment 7218798499](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218798499) · 3814 UTF-16 code units · body checksum FNV-1a-32 `ebd07c27` · direct curated source: no.

Sections: Fundamental obstacle

- ¶2: We test the explicit research criterion: obtain quantitative leverage for Erdős 142 beyond standard additive-combinatorial bounds. The following is a conditional spectral estimate, not an improvement in r_3(N).
- ¶3: Let m≥3 be odd, S⊆Z/m, h=1_S, K=|S|. Let Γ_S have vertices S and edges between distinct x,z when (x+z)/2∈S. As in step 3, S admits a progression-free section of D_{2m}→D_m (with the stronger convention on repeated endpoints) iff Γ_S is bipartite. Define the real symmetric reflection operator H on the whole Z/m by H_{xz}=h((x+z)/2), i.e. the sum of the permutation matrices of th […]
- ¶4: For a bipartition S=X⊔Y, the principal submatrix H_S has block form [I_X B; B^T I_Y], since all diagonal entries equal 1 and no same-color off-diagonal edges exist. Let σ_j be the singular values of B in decreasing order, and μ_j the magnitudes |hat h(r)| in decreasing order over nonzero frequency pairs, counting zeros. Put p=min(|X|,|Y|). Then $$ m\mu_j\ge (\sigma_j-1)_+,\quad […]
- ¶6: Related prior methods: https://www.sciencedirect.com/science/article/pii/S0166218X25002306 (Max-Cut formulations for linear-equation colorings); https://doi.org/10.1112/blms.13127 (general inertia bounds). The reflection operator argument above uses standard Fourier diagonalization and interlacing. No originality claim, no improvement of current Roth-type bounds, and no Lean ve […]

## 6. Research step 6 — unconventional route: ordered automata and memory complexity

[Comment 7218852239](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218852239) · 4256 UTF-16 code units · body checksum FNV-1a-32 `281fd95f` · direct curated source: no.

Sections: Block lemma · Unconditional memory lower bound for Behrend-scale sets · A precise conditional route to a better Roth bound · Algorithmic angle · Literature/status

- ¶4: Writing d(l)=r_3(2^l)/2^l, we get |A|/2^n≤(W d(l))^b. Using Bloom–Sisask's bound d(l)≤exp(−c l^{1/9}), for all sufficiently large l, $$ -\log(|A|/2^n)\ge\lfloor n/l\rfloor(c l^{1/9}-\log W). $$ Choosing l=ceil(max(l_0,(2 log(max(W,2))/c)^9)) yields, provided l≤n/2, $$ |A|/2^n\le\exp(-c' n/(1+\log W)^8). $$ In particular fixed-width automata admit only polynomially sparse AP-fre […]

## 7. Research step 7 — a self-consistency obstruction to compact extremizers, and a constructive width-density tradeoff

[Comment 7218892367](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218892367) · 5512 UTF-16 code units · body checksum FNV-1a-32 `8bdaa2a6` · direct curated source: no.

Sections: A. Sharper single-cut bound and multiscale obstruction · B. Explicit low-memory construction: width versus density · C. Research decision

- ¶2: Target: Erdős 142, k=3. The uniform compact-extremizer hypothesis proposed in step 6 is actually impossible in the parameter range that would improve the Roth bound. We also obtain an explicit width-constrained construction.
- ¶4: Additionally put D_j=D(2^j). This is nondecreasing (interval partition) and D_j≤C 2^{j/2}. For any 1/2<γ<1, the number of indices j≤J with D_j>2^γ D_{j−1}, ignoring finitely many initial indices with D_{j−1}=0, is at most J/(2γ)+O(1), by multiplying the ratios. Thus at a set of indices of lower density at least 1−1/(2γ), the single-cut estimate implies $$ \log W_K(2^j)\ge (2^{1 […]
- ¶7: For arbitrary n≥b², partition its complete b-bit digits into blocks of at most b digits; use an independently chosen maximal sphere in each block and fix any leftover (<b) bits to zero (e.g. at the most significant end). All digit restrictions ensure no carries across any boundary, so the Cartesian product is AP-free. Its log density deficit is at most (number of complete digit […]

## 8. Research step 8 — tensor rank, robust compression barriers, and exact tensor-network synthesis

[Comment 7218944332](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7218944332) · 6619 UTF-16 code units · body checksum FNV-1a-32 `9c7ddaf0` · direct curated source: no.

Sections: 1. Two incompatible tensor ranks of the AP relation · 2. Exact and approximate rank lower bounds for the indicator of an AP-free set · 3. Exact multiblock rank bound over arbitrary fields · 4. Positive computational direction: exact synthesis of Boolean tensor trains · Decision

- ¶2: Focus: Erdős 142, k=3. Correct the numerical benchmark used in earlier steps: Rushil Raghavan, *Improved Bounds for 3-Progressions* (March 27, 2026, https://arxiv.org/abs/2603.27045), reports r_3(N) ≤ N exp(−c(log N)^{1/6}/log log N). The earlier Bloom–Sisask 1/9 estimate remains valid but is weaker. We have not independently audited the new preprint. All earlier abstract argum […]
- ¶4: For N=2^n, group (x_i,y_i,z_i) at each bit position as one physical index of dimension 8. The same T_N has exact tensor-train rank 3 at every internal bit cut: the local factor L(c_i,x_i,y_i,z_i,c_{i+1}) is the indicator of x_i+z_i−2y_i+c_i=2c_{i+1}, with c_0=c_n=0 and c_i∈{−1,0,1}. At a cut after l low bits, the lower weighted sum divided by 2^l must equal the carry c. The upp […]

## 9. Research step 9 — a different approach: binary codes, Reed–Muller degree, and Walsh sparsity

[Comment 7219019733](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219019733) · 6714 UTF-16 code units · body checksum FNV-1a-32 `60121bfd` · direct curated source: no.

Sections: 1. Anchored affine cubes of actual integer progressions · 2. Degree and Fourier-sparsity lower bounds · 3. Complexity-sensitive supersaturation for arbitrary A · 4. Consequences for binary affine and linear codes · 5. Limitation and next target

- ¶2: Focus: Erdős 142 for k=3. This is a complexity-sensitive supersaturation result for the original integer AP relation, independent of the automaton and tensor-train assumptions in steps 6–8. It does not improve the unrestricted extremal bound.
- ¶4: For AP-free A and a∈A, writing f=1_A, the following identity on the Boolean cube is exact: $$ f(Y_a(t)) f(Z_a(t)) = 1_{t=0} = \prod_{i=1}^m(1-t_i). $$ More generally, for any field-valued nonzero function f supported on A, choose a with f(a)≠0; the right side is then multiplied by f(a)^2. No carry approximation is used.
- ¶8: For linear subspaces (containing binary zero) the exact answer is stronger: $$ \max\{\dim C:C\le F_2^n,\ C\text{ is integer 3-AP-free}\}=\lceil n/2\rceil. $$
- ¶10: Related literature search: Elsholtz–Pach, *Caps and progression-free sets in Z_m^n*, https://doi.org/10.1007/s10623-020-00769-0, employs binary fiber/coding ideas in finite abelian groups, which differ from binary encoding of integer addition. The original asymptotic problem remains open, https://www.erdosproblems.com/142. A more recent public result family 159 in https://githu […]

## 10. Research step 10 — target a real lower-bound improvement via certified torus-block optimization

[Comment 7219098822](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219098822) · 6238 UTF-16 code units · body checksum FNV-1a-32 `1ade6f84` · direct curated source: no.

Sections: Benchmark · General transfer criterion (the torus-block method of the 2024 paper) · Elementary obstruction to a one-dimensional improvement · Exact finite certification using piecewise quadratic potentials · A second obstruction useful for automated search

- ¶2: The exact Boolean complexity inequalities in step 9 do not give a density bound for unrestricted sets. Instead of adding further complexity-sensitive estimates, switch to a constructive target that would directly improve r_3(N).
- ¶7: More generally, a shared quadratic form F_i(t)=t^T Q t+a_i·t+b_i, Q symmetric and Q≽2I, allows a larger search class, including the form of the potential in equation (4.2) of the 2024 paper (after partitioning by its half-coordinate break). For fixed coefficients, the residual is $$ (x-z)^T(Q/2-I)(x-z)+2y^TQk+\tfrac12k^TQk+a_i\cdot x+a_l\cdot z-2a_j\cdot y+b_i+b_l-2b_j. $$ It i […]
- ¶9: Next target: take the known rational polygon construction with a fixed small rational ε in Definition 4.1 as seed, test its shared-Q potential with rigorous constraints, then vary/add cells and optimize area. Alternatively use d=3 and target volume >(7/24)^(3/2). For the simple fixed-curvature subclass test via rational LP; use exact verification for any candidate. No solver se […]

## 11. Research step 11 — analytic optimization of the published geometry; exact peeling test

[Comment 7219353368](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219353368) · 5820 UTF-16 code units · body checksum FNV-1a-32 `257250a4` · direct curated source: no.

Sections: 1. A sharp area barrier for a family containing the 2024 block · 2. Exact discrete midpoint peeling (alternative to generic LP) · Next target

- ¶2: Goal: improve the lower bound for Erdős 142 (k=3) beyond the leading constant 2√ln(24/7). Source: Elsholtz–Hunter–Proske–Sauermann, https://arxiv.org/pdf/2406.12290, Definition 4.1 and Proposition 2.2. The following rules out a natural parametric optimization and supplies a different exact discrete search criterion. Neither is an improved unrestricted bound.
- ¶4: This relaxes the original construction: at L=2/3 it contains T1,T2,T3 from Definition 4.1, with the small epsilon gap and extra 2a+b cutoff removed. We allow arbitrary holes and arbitrary potential, not just the original formula. The area nevertheless obeys $$ \mu(T)\le \frac7{24}-\frac32(L-2/3)^2. $$
- ¶6: The coordinate change (a,b)↦(a,s) has absolute Jacobian 1. In the low band s∈[L,L+1/2] the available fiber length is min(s,1)−1/2, because L+1/2≤5/4. Integrating gives 1/4−(1−L)²/2. In the high band s∈[L+1/2,L+3/4]⊆[1,3/2], the two opposite-half quadrants have total available length 3−2s; the circle maximum principle bounds the selected fiber length by min(1/2,3−2s). Its integr […]
- ¶8: **Criterion:** a potential satisfying all inequalities exists iff the classes can be peeled in order, at each step removing a class that is not the midpoint class of any recorded hyperedge whose three classes are still present.
- ¶10: Sufficiency: if classes C_1,...,C_h are removed in this order, assign F=d·3^{h-i} on C_i (d≥1). For every edge with distinct endpoints, the earliest removed participating class must contain an endpoint and cannot be its midpoint. So some endpoint has F≥3F(y), and F(x)+F(z)−2F(y)≥F(y)≥d≥||x−z||². The degenerate endpoint constraints are satisfied by constancy on classes. This yie […]
- ¶11: The criterion avoids numerical optimization for discrete feasibility and gives an explicit combinatorial obstruction core. A failed candidate can be pruned, and each infeasible core implies that any feasible subset cannot contain that entire core. This permits a search for large discrete blocks with iterative cuts. However, a grid-feasible block is NOT automatically a continuou […]

## 12. Research step 12 — actual logarithmic-factor refinement of the 2024 integer lower bound via anisotropic shells

[Comment 7219464157](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219464157) · 6839 UTF-16 code units · body checksum FNV-1a-32 `791bd5e9` · direct curated source: no.

Sections: 1. Use the actual two-dimensional potential, not just its isotropic consequence · 2. Concentrated shell rather than a partition of the whole range · 3. Anisotropic ellipsoid in the random embedding · 4. What changed quantitatively · 5. Three-dimensional search (negative preliminary outcome) · Status and next steps

- ¶2: **Candidate theorem (complete derivation below; independent review and priority audit pending):** $$ r_3(N)\gg \frac{N}{(\ln N)^{1/4}}\exp\big(-2\sqrt{\ln(24/7)\ln N}\big). $$ Compare the explicit bound at the end of Section 3, p. 8, of Elsholtz–Hunter–Proske–Sauermann, https://arxiv.org/pdf/2406.12290v1 : the same exponential factor times N/(ln N)^{3/2}, up to an absolute cons […]
- ¶6: Take delta² = n/(16 epsilon) N^{-2/n}. For the even n chosen below this tends to zero, so delta≤1. The union bound over positive integers j<N gives $$ \Pr_{\alpha\ \mathrm{Haar}}[\exists j<N,\ j\ge1:\ j\alpha\in E\bmod\mathbb Z^n] \le N V_n\delta^n(\epsilon/6)^{n/2} \le(\pi e/48)^{n/2}<1. $$ Multiplication by any nonzero integer preserves Haar measure. Fix alpha avoiding this e […]
- ¶7: Choose n even within distance 2 of 2 sqrt(ln N/ln(24/7)). Then delta²=n² N^{-2/n}/16→0, n^{-1/2}≍(ln N)^{-1/4}, and (n/2)ln(24/7)+2 ln N/n=2 sqrt(ln(24/7)ln N)+O(1) (indeed rounding error is o(1)). This proves the displayed candidate theorem, conditional only on the already published Proposition 2.2 and Corollaries 4.5, 4.7, not on an unproved construction.

## 13. Research step 13 — literature/priority audit (2026-11-27) and correction of the upper benchmark

[Comment 7219535136](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219535136) · 5020 UTF-16 code units · body checksum FNV-1a-32 `1a877c53` · direct curated source: no.

Sections: Lower bounds: the actual comparison · Upper bounds: important correction · Relevant newer research beyond the direct bounds

No explicit claim signal selected; inspect source before ruling out results.

## 14. Research step 14 — continuous marker constructions inspired by Hametner–Tyrrell; a certified obstruction for the original polygons

[Comment 7219716678](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219716678) · 6763 UTF-16 code units · body checksum FNV-1a-32 `26705beb` · direct curated source: no.

Sections: 1. A positive-measure analogue · 2. Simpler enlargement lemma and computational test · 3. Status

- ¶2: Focus: a genuine improvement of the leading constant in Erdős 142, while retaining the step-12 logarithmic refinement as the current candidate. Read the full-text v1 of Hametner–Tyrrell (https://arxiv.org/abs/2606.12194, sections 2–3, via the available ResearchGate text). Their finite-field product-beating construction uses two equal-size blocks A1,A2 and a zero marker, placing […]
- ¶4: Let U,V,W in the same d-dimensional torus be admissible, with mu(U)=mu(V)=v>0, mu(W)=w>0 and W disjoint from U,V. Assume no modular AP is possible with two entries in W and the third in either U or V, in any of the three positions; also none with one entry in each of U,V,W, in any positions. Put $$ B_j=U^{j-1}\times W\times V^{r-j},\quad B=\bigcup_{j=1}^{r}B_j. $$ Any modular A […]
- ¶6: Tested the source polygons T_e from Definition 4.1 (https://arxiv.org/html/2406.12290v1). For e in [0,.1], their area is 7/24−7e/12+3e²/4 (shoelace formula). For e=0, the closed limiting polygons have T_0+T_0 equal to the whole torus: an exact integer grid coverage check at q=24 splits each grid square along one of its two diagonals, with both triangles contained in some transl […]
- ¶7: For positive e, computed rigorous rational-grid upper bounds on the measure of the complement of T_e+T_e, by the following sufficient cell-coverage test. Scale coordinates by 2400; e corresponds to integer E=2400e. The closed polygons have vertices P1: (1600,0),(2400,0),(2400,400),(1200,1600),(1200,400); P2: (2400,400+E),(2400,1000),(2200,1200),(1600+E,1200); P3: (1200,1600+E), […]

## 15. Research step 15 — geometry of numbers barrier and exact progression-energy criterion for thick shells

[Comment 7219769740](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219769740) · 5326 UTF-16 code units · body checksum FNV-1a-32 `9b025b8c` · direct curated source: no.

Sections: 1. Minkowski obstruction for the short-difference strategy · 2. Exact probabilistic deletion criterion: count actual APs, not merely candidate differences · 3. Research decision

- ¶2: Focus on improving the actual integer lower bound, not merely auxiliary complexity estimates. The prior step-12 candidate remains N (ln N)^(-1/4) exp(-2 sqrt(ln(24/7) ln N)); no additional improvement is claimed here.
- ¶4: Let E=E_delta={w:Q(w)≤delta²} for the positive definite anisotropic form in step 12, and assume E contains no nonzero integer point (true at the asymptotic parameters used there, and after any fixed polynomial-in-n increase in delta). For any alpha in R^n form the unimodular lattice $$ \Lambda_\alpha=\{(j,j\alpha-z):j\in\mathbb Z,\ z\in\mathbb Z^n\}. $$ The symmetric convex bod […]
- ¶5: A stronger counting statement follows by averaging a translate of K/2 over a fundamental domain of Lambda: some translate contains at least vol(K/2)= (N-1)vol(E)/2^n lattice points (rounding up). Subtract one of these points from the others; their differences are distinct nonzero lattice points in K. Each j corresponds to at most one lattice point provided 2E contains no nonzer […]
- ¶8: In the thin anisotropic shell of step 12, the condition x+z=2y implies x-z mod Z^n∈E. Therefore J(S)≤p vol(E) (condition on y, use that 2h is Haar); define the incidence ratio chi(S)=J(S)/(p vol(E)). The random deletion bound gives at least Np/2 with u=1 whenever T_N J(S)≤Np/2, i.e. (for large N) N vol(E) chi(S)≤2 as a sufficient condition. This is an exact quantitative alterna […]
- ¶9: At the step-12 optimal dimension n≈2 sqrt(ln N/ln(24/7)), choose the baseline squared radius delta_0² by vol(E_delta0)=1/N (asymptotically delta_0²≍n/epsilon N^{-2/n}, epsilon=1/n). Enlarge to delta²=n^eta delta_0² with eta>0. This is still o(1), so the source anisotropic estimates continue to hold for a shell of width delta²/2. Concentration/pigeonhole guarantees a shell with  […]

## 16. Research step 16 — redesigned polygons, variable-curvature potential and midpoint-dependent ellipsoids

[Comment 7219983355](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219983355) · 9738 UTF-16 code units · body checksum FNV-1a-32 `8931c121` · direct curated source: no.

Sections: 1. Modified 2D block · 2. Two geometric facts for any modular AP x,y,z in T · 3. First simpler improvement (optional intermediate theorem) · 4. Bounded variable-curvature potential · 5. Concentration on a typical set (control geometric mean curvature) · 6. Midpoint-dependent ellipsoid and actual AP incidence · 7. Computational sanity check · Status

- ¶2: **Stronger candidate theorem, with a full derivation below (independent review and priority audit pending):** $$ r_3(N)\gg N(\ln N)^{1/4}\exp(-2\sqrt{\ln(24/7)\ln N}). $$ This improves the explicit lower bound in the last paragraph of Section 3 of Elsholtz–Hunter–Proske–Sauermann, https://arxiv.org/html/2406.12290v1, by a factor of order (\ln N)^{7/4}, and our step-12 bound by  […]
- ¶4: Let 0<e<1/12, c=7/6+e/2, s=a+b, t=s-c. Define T=L∪H_2∪H_3 with - L=T_1 of Definition 4.1 in the 2024 paper: a∈[1/2,1), b∈[0,1), 2/3<s≤7/6. - H_2: a∈[3/4,1), b∈[0,1/2), 7/6+e≤s≤17/12. - H_3: a∈[1/4,1/2), b∈[1/2,1), 7/6+e≤s≤17/12.
- ¶5: The two high-band polygons are translates by the order-two element (1/2,-1/2); this is a redistribution of the original high-band area. The low band has area 7/36. On a slice s in the high band each high polygon has a-coordinate length min(1/4,3/2−s). Integrate their combined length, 1/2 for s≤5/4 and 3−2s thereafter, to get 7/72−e/2. Thus $$ \mu(T)=7/24-e/2. $$
- ¶7: Define g(a)=(a mod 1/2)^2, with 0≤g≤1/4 and g(a)≥(a−1/2)^2 on T (the latter holds even for the low-a part, since a≥1/4). For two endpoints from the SAME band (both in L, or both in H_2∪H_3), there is a common affine coordinate u for their a-values: if both a<1/2 take u=a, otherwise take u=a−1/2. In the latter case a_x+a_z≥1, since in L both a≥1/2, while in the high band a≥1/2 i […]
- ¶10: These cases prove J≥0 for every modular AP, with no dependence of the potential's range on e. The small curvature near the seam is essential; do not try to replace it by a uniform positive constant.
- ¶13: For independent Haar slope alpha and intercept beta, let A={j∈[N]:j alpha+beta mod Z^n∈S}. As in step 15, E|A|=Np, and each integer AP with positive step has probability $$ I(S)=\int 1_S(y-h)1_S(y)1_S(y+h)\,dy\,dh $$ of lying in A. Conditional on y, 2h is Haar, so the necessary difference constraint implies I(S)≤p sup_{y∈S}vol(E_y). Since V_n≤(2π exp(1)/n)^{n/2}, choose delta²= […]

## 17. Research step 17 — targeted public benchmark recheck and proof audit (27 Nov 2026)

[Comment 7220022897](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7220022897) · 2064 UTF-16 code units · body checksum FNV-1a-32 `dfc4b6bc` · direct curated source: no.

- ¶2: The explicit bound in the last paragraph of Section 3 of https://arxiv.org/html/2406.12290v1 is indeed N exp(-2 sqrt(ln(24/7) ln N))/(10^9 (log_2 N)^(3/2)). The step-16 candidate has the same leading exponential and a positive (ln N)^(1/4) factor, so its claimed asymptotic improvement over this particular bound is (ln N)^(7/4), up to constants. Theorem 1.1 itself absorbs both f […]
- ¶3: Re-read the step-16 derivation: area integral, modular midpoint shifts, common affine coordinate for same-band endpoints, Hessian lower bound, opposite-band gap, typical-set selection, midpoint-dependent ellipsoid determinant, Haar independence and deletion argument, and dimension optimization are mutually consistent. In particular the exponentially small shell radius eventuall […]

## 18. Research step 18 — verified leading-constant improvement, optimized two-dimensional block, and research checkpoint

[Comment 7224167169](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7224167169) · 10010 UTF-16 code units · body checksum FNV-1a-32 `c9e7a895` · direct curated source: no.

Sections: A. Completed formal result (not a solution of Erdős 142) · B. Stronger analytical candidate (NOT Lean-verified) · C. Research decision and open obligations

- ¶3: The self-contained Mathlib proof at commit [b5741cbf](https://github.com/555tery/quandle-orbit-series/commit/b5741cbf519bfdd39a075be5c543ffe9eed05ffa) proves the following unconditional statement: for every real $$C>2\sqrt{\ln(250/73)},$$ there is an integer $N_0$ such that for every integer $N\ge N_0$, $$r_3(N)\ge N\exp(-C\sqrt{\ln N}).$$ In particular this strictly improves t […]
- ¶4: - [Geometry.lean, immutable revision](https://github.com/555tery/quandle-orbit-series/blob/b5741cbf519bfdd39a075be5c543ffe9eed05ffa/lean/QuandleResearch/Proofs/Erdos142/Geometry.lean) - [Strict comparator CI](https://github.com/555tery/quandle-orbit-series/actions/runs/46033218604): completed successfully; Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron al […]
- ¶5: The paper-to-Lean statement uses explicit finite sets in [1,N] with x+z=y+y implying x=z, so no ambiguous progression convention is needed. The proof establishes a lower bound, not an asymptotic equivalent or a prize solution. Priority relative to all literature remains to be audited.
- ¶8: Integrating the profiles yields $$v(b)=\int_0^{1/2}L_b(s)\,ds+\int_0^{1/3}H_b(t)\,dt =1/2-b/12-1/(8b).$$ The lower integral is 1/4-b/18; the upper integral is 1/4-b/36-1/(8b). The maximum within this one-parameter family occurs at b=sqrt(3/2), with $$v_*=(6-\sqrt6)/12.$$ A nearly optimal rational choice is b=60/49, for which v=6959/23520. This is a convenient formalization targ […]
- ¶9: **Modular midpoint check.** Write the AP equations as 2s_y=s_x+s_z+k and a_x+a_z-2a_y=j with integers k,j. The s-range is (0,5/6), so a positive k must be 1, with y in the upper band. If both endpoints are lower, writing t_y=(s_x+s_z)/2, the sum of the two lower radii and twice the upper midpoint radius is at most $$1/2-b/3+b t_y+(b/3-b t_y)=1/2.$$ If one endpoint is lower at s […]
- ¶10: **Bounded, variable-curvature potential.** Put t=s-1/2, and let u be the local horizontal coordinate in the selected arc; |u|<1/4. Define $$F(s,u)=12s+t^2(4+u^2).$$ A uniform bound is 0<=F<12. For each modular AP in the block the candidate inequality is $$J=F(x)+F(z)-2F(y)\ge (s_x-s_z)^2+(t_x^2/16)(a_x-a_z)^2.$$ Here is the case check: - k=0, same band endpoints: their midpoint […]
- ¶11: **Tensor product and typical set.** Take m independent blocks, with product volume v(b)^m. Under normalized uniform measure, the t-marginal has bounded density, so E[-ln|t|] is bounded and nonnegative. Markov's inequality supplies an absolute K for which prod_i |t_i|>=exp(-Km) on a set of probability >=3/4. Chebyshev places the sum of F in an interval of length O(sqrt(m)) on a  […]
- ¶14: - Preserve A unchanged as a reproducible checkpoint. In a separate extension, first formalize the rational density improvement: approximate 6959/23520 from below by rational grid certificates with a small positive fixed gap and reuse the existing deterministic transfer. This suffices for the leading-constant statement with every C>2 sqrt(ln(23520/6959)). A full log-factor proof […]

## 19. Research step 19 — explicit asymptotic prefactor and branch-aware progression counting

[Comment 7225388287](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225388287) · 5541 UTF-16 code units · body checksum FNV-1a-32 `500f9b77` · direct curated source: no.

Sections: 1. Geometry and the smaller potential · 2. Product shell and concentration with explicit coefficient · 3. Branch-aware AP incidence and deletion

- ¶2: This records the analytical follow-up to step 18B, **not a new Lean-verified theorem**. Keep the verified checkpoint in step 18A unchanged. Write \(v=(6-\sqrt6)/12\), \(b=\sqrt{3/2}\), and use exactly the lower and upper arc profiles \(L_b,H_b\) and real lifts from step 18B, with the seam omitted. In local coordinates \((s,u)\) put \(t=s-1/2\). The lower band has one arc centre […]
- ¶3: **Analytical candidate.** \[ \liminf_{N\to\infty}\frac{r_3(N)}{N(\ln N)^{1/4}\exp(-2\sqrt{\ln(1/v)\ln N})} \ \ge K, \qquad K=\frac{4\,2^{-\tau}\exp(-\kappa-1)}{(2\pi)^{3/2}\sigma(\ln(1/v))^{1/4}}. \] Here the potential is \(F=\lambda s+t^2(A+u^2)\), with \(A=1/5,\lambda=51/500\); \(\sigma^2=\operatorname{Var}(F)\), \(\kappa=\mathbb E[-\ln D]\), \(D=|t|\sqrt{A-3u^2}/2\), and \(\ […]
- ¶10: If \(x,y,z\) all lie in the shell, the sum of nonnegative block gaps is at most \(2w\). For exponentially small \(w\), downward shifts and opposite-band endpoints are impossible, by the uniform downward gap and the \(m^{-2}\) seam exclusion. In each block the real endpoint differences therefore satisfy \(\sum \Delta_i^TM_{y,i}\Delta_i\le2w\). The \(2m\)-dimensional Euclidean el […]
- ¶11: The explicit prefactor improves the earlier loose \(12s+t^2(4+u^2)\) estimate, while the leading exponential and the logarithmic exponent \(1/4\) are unchanged. No new result on the exponent \(1/2\), no priority claim, no independent review or Lean verification. Issue remains open. The proof uses classical concentration and deletion methods; the candidate contribution is the op […]

## 20. Research step 20 — band-dependent rational perspective potential

[Comment 7225407188](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225407188) · 5475 UTF-16 code units · body checksum FNV-1a-32 `1a97dc9f` · direct curated source: no.

Sections: 1. Strict gap for every nondegenerate modular AP of the block · 2. Local ellipsoid bound (Taylor error controlled) · 3. Numerical check, reproducibility and status

- ¶6: For an unshifted AP with opposite-band endpoints, \(t_xt_z<0\) and \(t_y=(t_x+t_z)/2\). Put \(G=1600/801<2\). The gap satisfies \[ J\ge t_x^2+t_z^2-2G t_y^2 \ge(1-G/2)(t_x^2+t_z^2). \] In particular, excluding \(|t|<m^{-2}\) gives a uniform positive lower bound of order \(m^{-4}\) for these gaps.
- ¶9: Take \(m\) blocks and exclude \(|t|<m^{-2}\), as in step 19. For a shell of exponentially small width \(w\), every AP lies in the same-band unshifted case in every block. The Hessian on the same-band rectangle is uniformly Lipschitz, and its least eigenvalue along a segment off the excluded seam is at least a fixed constant times \(m^{-4}\), by its determinant and bounded trace […]
- ¶12: Composite midpoint quadrature, with 8000 equal vertical intervals in each band and 256 equally spaced local-coordinate midpoints on each horizontal slice, gives \(\sigma\approx0.0743323526,\kappa\approx1.30012147,\tau\approx0.385017008\), hence \(K\approx0.24968084\). For each band, integrate any function \(f(s,u)\) by taking vertical weight equal to interval length times the t […]

## 21. Research step 21 — exploiting endpoint-level agreement inside the ellipsoid

[Comment 7225434766](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225434766) · 5099 UTF-16 code units · body checksum FNV-1a-32 `d7242e22` · direct curated source: no.

Sections: 1. Two necessary conditions, not just the quadratic gap · 2. Volume of a ball intersected by a slab · 3. Enlarged shell and optimized integer dimension

- ¶2: A direct refinement of step 20 (analytical, not Lean-verified). The leading exponential and logarithmic power are unchanged. Write \(a=\ln(1/v)\), where \(v=(6-\sqrt6)/12\), and let \(K_{20}\) be the exact integral expression in step 20 (numerical estimate about 0.24968). We obtain \[ \liminf_{N\to\infty}\frac{r_3(N)}{N(\ln N)^{1/4}\exp(-2\sqrt{a\ln N})} \ge e^{a/2}K_{20}=\frac […]
- ¶8: In dimension \(n=2m\), the cross-sectional volume of the ball perpendicular to \(G\) is at most \(V_{n-1}R^{n-1}\), where \(V_n\) is the unit-ball volume. Integrating across the slab shows its fraction of the ball volume is at most \[ \frac{2(1+o(1))w}{\|G\|R}\frac{V_{2m-1}}{V_{2m}} =O(\sqrt w), \] using \(V_{2m-1}/V_{2m}=O(\sqrt m)\). This is an exponentially small extra facto […]
- ¶11: The same CLT plus pigeonhole argument yields shell measure at least \((1-o(1))v^m w/(\sigma\sqrt{2\pi m})\). Independent Haar slope and intercept and deletion of one vertex per AP now give \[ r_3(N)\ge(1-o(1))\frac{4\,2^{-\tau}e^{-\kappa-1}}{(2\pi)^{3/2}\sigma}\, N\sqrt m\,v^m N^{-1/(m+1/2)}. \] Take \(m\) nearest to \(\sqrt{\ln N/a}-1/2\). Completing the optimization with \(j= […]

## 22. Research step 22 — asymmetric power-perspective potentials and exploratory 3D search

[Comment 7225517322](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225517322) · 6661 UTF-16 code units · body checksum FNV-1a-32 `ee6d9b0b` · direct curated source: no.

Sections: 1. Validity of the potential · 2. Transfer · 3. Executed quadrature · 4. Leading-constant exploration (negative numerical results only)

- ¶2: Direct analytical refinement of step 21, not Lean-verified. Keep its geometry \(v=(6-\sqrt6)/12\), \(b=\sqrt{3/2}\), lower/upper arc profiles, and local coordinates. Let \(B\in\{L,H\}\) be the band, \(t=s-1/2\), \(h_B=1-c_Bu^2\). Use \[ F_B(s,u)=\lambda s+\alpha_B |t|^{p_B}h_B^{1-p_B}, \quad (p_L,p_H)=(19/10,51/20),\ (\alpha_L,\alpha_H)=(1,9/2),\ (c_L,c_H)=(799/100,799/25),\ \l […]
- ¶4: Both bands satisfy \(h_B\ge801/1600>1/2\). In a band the Hessian of \(f=\alpha |t|^p h^{1-p}\) has \(f_{tt}=\alpha p(p-1)|t|^{p-2}h^{1-p}>0\), and \[ \det\nabla^2 f=-\alpha^2 p(p-1)^2 |t|^{2p-2} h^{1-2p}h''=2c\alpha^2p(p-1)^2 |t|^{2p-2}h^{1-2p}. \] This follows by differentiating \(f\); the terms involving \((h')^2\) cancel in the determinant. The real midpoint relation in loca […]
- ¶6: For a downward vertical shift, \(r=s_y\in(0,1/3)\) and \(a_r=1/2-r\); the midpoint is lower. Ignoring both nonnegative nonlinear endpoint terms gives \[ J\ge \lambda-2a_r^{p_L}(1-c_L u_0(r)^2)^{1-p_L},\qquad u_0(r)=L_b(r)/2=1/4-b/6+br/2. \] The expression subtracted from \(\lambda\) decreases with \(r\): writing \(u=u_0(r)\), \(h=1-c_Lu^2\), the logarithmic derivative of \(a_r^ […]
- ¶8: Use step 21, with seam cut \(|t|\ge m^{-2}\). Although derivatives of the lower-band potential are not bounded at the seam, on segments within either band and outside the cut all derivatives up to third order are bounded by fixed powers of \(m\); the minimum Hessian eigenvalue is bounded below by an inverse fixed power of \(m\), by the determinant and trace. As the shell width  […]
- ¶12: Ran sampled-midpoint linear programs with vertical grid denominator 96, lower length \(l\) and upper length \(h\) independently in \(\{16,18,\ldots,48\}/96\), one lower arc and two upper arcs. Variables are slice widths capped at 1/2; for each grid upward AP impose the step-18B sufficient inequalities \(L_x+L_z+H_y\le1\) or \(2L_x+H_z+2H_y\le1\). Best sampled objective 0.295940 […]
- ¶13: No leading-constant or exponent improvement in this step. No independent review, priority claim or Lean verification. Preserve the verified checkpoint and keep the issue open.

## 23. Research step 23 — correlated clipped-cube fibres in three and higher dimensions

[Comment 7225623262](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225623262) · 6317 UTF-16 code units · body checksum FNV-1a-32 `a86f1eb3` · direct curated source: no.

Sections: 1. Explicit construction and proof · 2. Executed exploratory searches

- ¶2: This step returns to geometric density rather than prefactor optimization. It yields an explicit non-product 3D block of volume \(5/32=0.15625\), exceeding the product of the step-18B block and a half-length interval (\(v/2\approx0.147938\)), but **not** exceeding \(v^{3/2}\approx0.160940108\). Thus it does not improve the best asymptotic lower bound.
- ¶7: For any fixed \(0<\epsilon<1/8\), remove \(|s-1/2|\le\epsilon\). The bounded potential \(F(s,u)=M s+K s^2+\|u\|_2^2\), \(K=\epsilon^{-2}, M=2\), has midpoint gap at least the squared toroidal endpoint distance times \(1/2\) for every AP on the truncated block. Indeed, unshifted same-band gaps are \(K(s_x-s_z)^2/2+\|u_x-u_z\|_2^2/2\). Unshifted opposite-band endpoints have \(|s_ […]
- ¶8: The volume of \(P(r)\) for \(1/4\le r\le1/2\) is \(1/4-2(1/2-r)^2\). Therefore the untruncated lower and upper volumes are \(5/48\) and \(5/96\), respectively, giving \(5/32\). The truncated volumes converge to this as \(\epsilon\to0\). Tensoring \(m\) truncated blocks and summing their bounded potentials permits the usual thin-shell random torus embedding and short-difference  […]
- ¶12: Second, keep the coordinate caps fixed and vary only the \(\ell_1\) cap with \(s\). A fibre with normalized cap \(l\) has volume \(2^{-k}F_k(kl)\), where \(F_k\) is the Irwin–Hall CDF for the sum of \(k\) independent uniform [0,1] variables. With lower length 1/2, upper length 1/3, use the profiles above with \(R=2\). Scan \(A\) in increments 0.01, \(B\) in increments 0.025 up  […]

## 24. Research step 24 — strict leading-constant improvement via nested nonconvex 3D fibres

[Comment 7225739407](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225739407) · 9593 UTF-16 code units · body checksum FNV-1a-32 `45e8ece6` · direct curated source: no.

Sections: 1. Planar ingredients · 2. Three-dimensional construction · 3. Exact rational volume certificate · 4. Transfer and leading constant · 5. Exploratory numerical context and status

- ¶7: For fixed \(\epsilon>0\), remove \(\epsilon\)-neighborhoods of all three internal outer vertical regime boundaries (the lower switch \(s=7/23\), seam \(s=1/2\), upper switch \(s=1/2+9/92\)), and use \(Q_\epsilon\) instead of \(Q\). This loses \(o(1)\) volume as \(\epsilon\downarrow0\). Each of the four remaining vertical intervals carries one fixed bounded horizontal potential  […]

## 25. Research step 25 — a four-dimensional recursive block with a strictly better leading constant

[Comment 7225813718](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225813718) · 8695 UTF-16 code units · body checksum FNV-1a-32 `e0d9955b` · direct curated source: no.

Sections: 1. General nesting mechanism in this instance · 2. Rational volume certificate · 3. Transfer

- ¶6: Take fixed positive cuts around outer regime boundaries and use the cut \(T_3\) from step 24 inside its fibres. All lost measure tends to zero with the cuts. Within an unshifted AP with endpoints in the same interval, the horizontal potential is a fixed bounded potential, valid for its translated \(T_3\) or cube, composed with the upper doubling affine map when appropriate. The […]
- ¶8: Reproducible rational lower-volume algorithm used in this run: 1. Work in real variables \((z,x,y,R)\), where \(z\) is the inner block's outer vertical coordinate, and \((x,y)\) are the base planar fibre coordinates of step 24. Split the inner \(z\)-bands at \(0,1/2,3/4\) and the profile radius switch \(23/50\). The planar radius is \(9/50+(23/25)z\) in the lower band, \(39/25- […]
- ¶9: For a comparison against the actual uncut step-24 block, not just its previous lower bound, use right Riemann sums in its exact planar slice formulas. At denominator 1000 this gives \(V_3\le240480727/1472000000=0.16337005910326086\ldots\) (the left sum exactly reproduces step 24). The comparison \((V_4^0)^3>(240480727/1472000000)^4\) was checked using rational arithmetic. Thus  […]

## 26. Research step 26 — radius-adaptive planar blocks give a stronger three-dimensional leading constant

[Comment 7225887208](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225887208) · 7736 UTF-16 code units · body checksum FNV-1a-32 `fbed63e1` · direct curated source: no.

Sections: 1. Planar family, including b > 3/2 · 2. Fixed rational adaptive construction · 3. Exact certificate and reproducible arithmetic · 4. Transfer and exploratory context

- ¶2: **Analytical candidate, not Lean-verified.** A fixed rational construction yields \[ V_3\ge V_{26}=\frac{307054212435832831}{1870139082240000000} =0.1641879020399124\ldots. \] Consequently for every \(C>2\sqrt{(2/3)\ln(1/V_{26})}=2.194990516532913\ldots\), \(r_3(N)\ge N e^{-C\sqrt{\ln N}}\) for all sufficiently large integers \(N\). The rational comparison \(V_{26}^4>V_{25}^3\) […]
- ¶5: The proof of admissibility does not require \(b\le3/2\): an upward vertical shift forces midpoint upper; two upper endpoints are impossible by the vertical range. For two lower endpoints the sum of horizontal endpoint radii and twice midpoint radius is bounded by \[ 1/2-b/3+b t_y + b/3-b t_y=1/2, \quad t_y=(z_x+z_z)/2. \] For mixed endpoints the analogous sum is bounded by \[ 1 […]
- ¶7: Use precisely the outer profiles of step 24, \(R_L(s)=9/50+(23/25)s,\ 0<s<1/2\), \(R_H(t)=16/25-(46/25)t,\ 0<t<1/4\). For \(R<0.44\), take the clipped-square fibre \(P_R\). For larger \(R\), use \(E_R=D_R\cap(Q_b-(0,c))\) with the following constant rational parameters on the open radius intervals (decimal numbers here are exact terminating rationals): | radius interval | b | c […]
- ¶11: For the other integrals use lower Riemann sums with step \(1/4000\) (all intervals have integer multiples of this length). Monotonicity in \(R\) for each fixed \(b,c\) gives a rigorous lower bound. Each sample was evaluated by rational polygon clipping: - Start with the lower rectangle \([-1/4,1/4]\times[-1/2,0]\); intersect it with the halfplanes \(\pm x-(b/2)y\le1/4+b/12\). - […]
- ¶14: Apply the fixed-cut, tensor-power, Haar slope avoidance and bounded-potential shell argument of step 24 in dimension \(3m\). The map \(L_0\) is surjective and preserves Haar measure. A cut volume \(V_\epsilon\to V\ge V_{26}\) yields \(r_3(N)\gg_\epsilon N\sqrt m V_\epsilon^m N^{-2/(3m)}\). Optimizing the integer \(m\) and then choosing a sufficiently small fixed cut proves the  […]
- ¶15: Exploration used FFT correlations between sampled planar blocks and diamond indicators, first for fixed \(b=1.2\), then varying b and modest shears. The latter suggested an adaptive envelope near volume 0.1642. A second scan with no shear, 400x400 grids, b in [1,2.1] with spacing .05, and vertical center shifts in .01 increments proposed rational candidates. Finally, exact midp […]

## 27. Research step 27 — anisotropic diamonds and an extended upper band

[Comment 7225941981](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7225941981) · 7786 UTF-16 code units · body checksum FNV-1a-32 `7f6bc9a2` · direct curated source: no.

Sections: 1. Geometry · 2. All upward shifts are impossible · 3. Fixed-cut potential and transfer · 4. Exact volume (not a Riemann approximation) · 5. Executed exploration and status

- ¶2: **New analytical candidate, not Lean-verified.** An explicit rational 3D block has exact uncut volume \[ V_{27}=\frac{24861447847945279}{150189137280000000}=0.16553426098716903\ldots, \] strictly exceeding the certified step-26 volume (exact rational comparison executed). For every \(C>2\sqrt{(2/3)\ln(1/V_{27})}=2.190024103709949\ldots\), the construction gives \(r_3(N)\ge N e^ […]
- ¶4: In the signed representatives of the horizontal 2-torus define the weighted diamond \(D_R^*=\{a:(6/5)|a_1|+(4/5)|a_2|<R\}\), and use \(\|\cdot\|_*\) for this weighted norm on real vectors. For all radii below .43 use \(E_R=D_R^*\cap(-1/4,1/4)^2\); for larger radii use \(E_R=D_R^*\cap(Q_b-(0,c))\), with \(Q_b\) exactly as in step 26. Parameters (all terminating decimals are exac […]
- ¶10: As in step 26, remove fixed small neighborhoods of all outer vertical switches (including the seam and \(t=1/4\)) and inner planar seams. In each resulting interval the horizontal potential is that of the square or of a fixed translated \(Q_b\) (and in upper intervals composed with the doubling map). Its gap is nonnegative and controls the squared toroidal distance of endpoint  […]
- ¶12: Let \(f(R)=\mu(E_R)\). The ascending upper profile switches at \(t=9/224\), its maximum radius is \(23/40\), and its descending radius just before \(t=1/4\) is \(11/60\). The extra upper interval starts at radius \(3/40\) and ends at zero. Haar measure is preserved by the affine doubling map. Thus \[ V_{27}=\frac1B\left(I_1+\frac{I_2+I_3+I_4}{2}\right), \] where the integration […]
- ¶13: Reproducible exact algorithm (executed): 1. Generate rational polygons for the square or \(Q_b\) from the step-26 halfplanes. Translate each \(Q_b\) polygon vertically by \(-c+j\), \(j=-1,0,1\), and clip to signed representatives. Split each piece into the four sign quadrants by clipping to the corresponding halfplanes through zero; discard zero-area pieces. 2. In a quadrant wi […]
- ¶15: First reconstructed the step-26 planar polygon family and optimized the old two affine outer radii numerically against the pointwise envelope of those fixed planar candidates; best estimated volume ~0.164201. Extending the upper profile using the mixed-endpoint constraint with the ordinary L1 norm yielded ~0.164251. Then a 600x600 midpoint grid, weighted radii with horizontal w […]

## 28. Research step 28 — exact adaptive anisotropic volume and a bound at the limiting constant

[Comment 7226018188](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226018188) · 9567 UTF-16 code units · body checksum FNV-1a-32 `66f8a68d` · direct curated source: no.

Sections: 1. Geometry and exact integration · 2. Quantitative hinge potentials: cuts may now shrink with dimension · 3. Transfer at the exact limiting leading constant · 4. Executed exploration

- ¶2: Analytical candidate, not Lean-verified or independently reviewed. The step-27 family admits a further exact improvement: \[ V_{28}=\frac{554117926800029961121110236269301429045128156754615821}{3346042562979001720366802845736072095434952677360000000} =0.16560396838069372\ldots>V_{27}. \] Let \(a=\ln(1/V_{28})\), \(C_{28}=2\sqrt{2a/3}=2.189767764652419\ldots\). In addition to th […]
- ¶5: If \(f(R)\) denotes the resulting fibre area, let \(I(l,r)=\int_l^r f(R)dR\). The exact total volume is \[ \frac1B\left[I(A,A+B/2)+\frac12\{I(C_0,P)+I(E,P)+I(0,T)\}\right], \quad P=(1-2A+C_0)/2,\ E=1-2A-B/2,\ T=D-B/2. \] Here \(P=.569,E=.183,T=.079\). The four integrals, computed in Python with fractions.Fraction using the step-27 exact polygon algorithm, respectively equal \[  […]
- ¶8: Set \[ F_\epsilon(s,a)= (2H_\epsilon+1)s+s^2+ \frac{2H_\epsilon+1}{\epsilon}\sum_{\gamma\in S}(s-\gamma)_+ +f_I(a). \] This has range \(O(\epsilon^{-2})\), rather than \(O(\epsilon^{-4})\) from a large outer quadratic coefficient. In an unshifted AP with endpoints in different outer intervals, a boundary between them has hinge gap \(\min(s_z-\gamma,\gamma-s_x)\ge\epsilon\) (ord […]

## 29. Research step 29 — bounded gluing potentials without positive-width cuts

[Comment 7226052569](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226052569) · 8514 UTF-16 code units · body checksum FNV-1a-32 `0f43999f` · direct curated source: no.

Sections: 1. Bounded gluing lemma · 2. Inner planar blocks, then the outer 3D block · 3. Midpoint-dependent volume and integrability

- ¶2: **Analytical candidate:** using the exact uncut volume \(V=V_{28}\) and geometry of step 28, the following improves its logarithmic factor by \(\ln N\): \[ r_3(N)\gg N(\ln N)^{1/4}\exp(-2\sqrt{(2/3)\ln(1/V)\ln N}). \] The leading constant is unchanged (approximately 2.18976776465). The exact rational volume is inherited from step 28, not independently recomputed here. No new pr […]
- ¶4: Suppose a block has vertical coordinate \(s\in(0,1)\) with finitely many disjoint vertical regime intervals \(I=(l,r)\) (boundaries omitted), no upward modular vertical midpoint shifts, and a bounded nonnegative horizontal potential \(f_I\) in each regime. For an unshifted modular AP with all three points in the same regime, suppose the horizontal gap \(J_f=f_x+f_z-2f_y\ge0\) a […]
- ¶7: In each step-28 inner \(Q_b\) use original vertical coordinate \(z\in(0,5/6)\), intervals \((0,1/2),(1/2,5/6)\), and local horizontal \(u\) as in step 26. The horizontal potential \(u^2\) has nonnegative gap \(J_f=(u_x-u_z)^2/2\) in an unshifted same-band AP by the real midpoint identity there; the difference-square condition follows from \(|u|<1/4\). The endpoint upper arc lab […]
- ¶8: For the outer step-28 block take intervals determined by its finitely many regime boundaries and profile breakpoints. Within each interval the horizontal fibre lies in a fixed square or a fixed translated planar block. In an upper interval use its affine doubling image; affine maps preserve APs. For a square use its ordinary squared norm as \(g\), and set \(w_{\rm in}=1\). For  […]
- ¶11: For m independent copies, Markov's inequality supplies a fixed K with relative measure at least 3/4 to the set where \(\prod D(y_i)\ge e^{-Km}\). The sum of bounded potentials has variance O(m); Chebyshev concentrates at least 3/4 of its mass in an interval of length O(sqrt(m)). Intersect these sets and partition the concentration interval into bins of width \(w\le1\). One shel […]
- ¶12: For a modular AP in S, the total gap is at most \(2w\); each block gap is nonnegative. For a fixed midpoint \(y\in S\), the signed coordinatewise minimal representatives of the image endpoint difference \(L_0^{\times m}(2h)\) must lie in the ellipsoid given by summing the weighted squared coordinate distances, with squared radius \(2w/c_*\). Its projected Haar measure is at mos […]
- ¶13: Independent Haar slope and intercept in the product torus give an integer preimage with expected size Np. Each fixed positive-step integer AP has independent Haar image midpoint and step, so its probability of inclusion is at most p/N. There are at most N²/4 such APs. Deleting one vertex per AP gives an AP-free subset of size at least 3Np/4 for some embedding. Consequently \[ r […]

## 30. Research step 30 — independent planar band parameters and independent exact volume recomputation

[Comment 7226156572](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226156572) · 5956 UTF-16 code units · body checksum FNV-1a-32 `19da7b09` · direct curated source: no.

Sections: 1. Generalized inner planar family · 2. Exact choice of new fibres · 3. Executed computation and reproduction

- ¶2: Analytical candidate, not Lean-verified. Keep the step-28 outer anisotropic profiles and weights, and enlarge the inner planar family. An independent Python Fraction calculation in this turn reproduced the exact step-28 rational volume without discrepancy, and certified the improved volume \[ V_{30}=\frac{7614347273434663773245114303338763571280504907633972637768190378836144653 […]
- ¶5: Proof of upward-wrap exclusion: an upward vertical shift has midpoint upper, \(t_y=(z_x+z_z)/2\), and cannot have two upper endpoints. For two lower endpoints, the horizontal center mismatch has distance 1/2 from the integers, whereas the strict radii sum is bounded by \[ L(z_x)+L(z_z)+H(t_y)\le1/2. \] For mixed endpoints with lower z_x and upper 1/2+t_z, the midpoint has \(t_y […]
- ¶10: The independent exact calculation used Python fractions.Fraction for every coordinate, residual, intersection and integral. For reproducibility: - Generate the lower polygon from rectangle [-1/4,1/4] × [-1/2,0], clipping by ±x−By ≤ A+B/2. - For each upper center a=±1/4, take rectangles [a−1/8,a+1/8] × [0,1/4] and [a−1/8,a+1/8] × [1/4,1/2]. Clip both by ±(x−a)−By ≤ C/2 and ±(x−a […]
- ¶11: The bounded step-29 gluing gives the same diagonal weighted-gap estimate with integrable log determinant on the new finite set of regimes. Tensorization and deletion transfer yield the stated log-factor and leading constant. This is an analytical candidate relying on the earlier transfer proof; the present independent recomputation is of volume, not an independent review of tha […]

## 31. Research step 31 — certified piecewise-linear profile LP, exact improvement, and 4D exploration

[Comment 7226239964](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226239964) · 9225 UTF-16 code units · body checksum FNV-1a-32 `dd31a879` · direct curated source: no.

Sections: 1. Outer profile optimization · 2. A larger inner family with finite LP certificates · 3. Exact new fibres · 4. Other executed exploration · 5. Status

- ¶2: Analytical candidate, not Lean-verified. Independently recomputed both exact V28 and V30 with Python Fraction and recovered the exact previously recorded rationals. Optimizing the outer affine profiles with the fixed V30 fibre table, then replacing three inner fibres by certified piecewise-linear profiles, gives \[ V_{31}= 1298057397243815367160353002727211805625173049116821977 […]
- ¶4: Keep weighted norm \(1.19|x|+.81|y|\) and all step-30 radial fibres (before the three replacements below). Choose exact rational outer parameters \(A=.17627,\ B=.92566,\ C_0=.49218\), \(D=1/2-A-C_0/2+B/2\), using step-28 profiles and modular exclusions. Terminating decimals are exact. In particular \(D<1-2A\), the first-quarter minimum switches inside (0,1/4), and all employed  […]
- ¶6: Fix even n=60, lower support (0,1/2), upper support (0,h/n) in the t coordinate, 0<h<=30. Lower arc radius L(z), upper two arcs centred ±1/4 with radius H(t)/2. Use continuous piecewise-linear L,H, linear between consecutive grid nodes, with values in [0,1/4]; nonpositive radii mean empty. For upward exclusion require \[ L(x)+L(z)+H((x+z)/2)\le1/2 \] whenever both lower endpoin […]
- ¶7: Finite certificate: it suffices to check the first inequality at x=i/n,z=j/n for all integer 0<=i,j<=n/2 with i+j<=2h, and the second at x=i/n,t=j/n for 0<=i<=n/2,0<=j<=h,i+j+n/2<=2h. Midpoint values are interpolated at half-integer indices. Indeed the support domains are polygons cut by vertical/horizontal node lines and diagonal lines where the midpoint argument is a node. Al […]
- ¶14: CORRECTION to the two H arrays above: each must contain h+1 nodes. The exact executed arrays for the last two are, respectively, H=[21042,23310,24999,24999,24999,24999,24999,24999,24999,24999,22731,20462,18527,17460,15260,11386,9117,6848,5493,3915,1647] and H=[21882,24151,24999,24999,24999,24999,24999,24999,24999,23756,21487,19218,18085,16689,14420,10142,7873,5605,5018,3075,806 […]
- ¶15: Rational gains over V_affine, including outer radial integration weights, in table order: 336387263137130391487208893941/5198434639108818544832875958140000000; 417849803908867686487385643597172021/3552579177306812843666486758131384000000000; 158347502963800834098078538796678538369658069246279/205352095621055570841742780169916321227504397619200000000. Each is positive; sum ~9.53 […]
- ¶18: Four-dimensional exploratory search: generated 2^19 scrambled Sobol points in the 3-torus (seed 42), accepted 86814 by the exact-shape membership formulas in floating point for V_affine (empirical mass .165584564). Used every second accepted point for empirical radial CDFs, rescaling by V_affine, with 30 translations (vertical centres .375,.4375,.5,.5625,.625 and horizontal cen […]
- ¶20: The exact improvement is small; no reduction of exponent 1/2. The finite LP certificate is a systematic extension of the geometric search, not proof of optimality. No independent review of full proof, priority audit, Lean verification, or code commit. Keep issue open and verified checkpoint unchanged.

## 32. Research step 32 — concentration amplification using a product block (dimension 223)

[Comment 7226298169](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226298169) · 10491 UTF-16 code units · body checksum FNV-1a-32 `a50da265` · direct curated source: no.

Sections: 1. General concentration amplifier · 2. Verification of the step-31 block and its marginal · 3. Rigorous discrete convolution certificate · 4. Bounded potential and transfer in the amplified block

- ¶2: **New analytical candidate, not Lean-verified.** Starting from the step-31 block \(T\subset\mathbb T^3\) of exact volume \(V=V_{31}\), construct a block of dimension 223 with volume at least \[ W_0=\frac{2530393779}{4000000000}V^{74}. \] This yields \[ r_3(N)\gg N(\ln N)^{1/4}e^{-C_{32}\sqrt{\ln N}},\quad C_{32}=2\sqrt{\frac{2}{223}\left(74\ln(1/V)+\ln\frac{4000000000}{25303937 […]
- ¶7: Since the coordinates of the normalized product T^m are independent between copies, the law of large numbers gives \(P_m\to1\). If \(V^{1/d}<3/4\), for sufficiently large fixed m one has \((3/4)P_m>V^{1/d}\). This implies \(((3/4)P_mV^m)^{1/(dm+1)}>V^{1/d}\), a strict normalized-density improvement. This is a general sufficient condition, not a claim it can be iterated indefini […]
- ¶9: Independently reconstructed the step-31 radial table (steps 28, 30 and 31 replacements). Used the corrected H arrays of step 31 only. Checked every finite profile inequality of its three LP blocks exactly; in integer units 1/100000, their respective maxima for lower-lower and mixed inequalities were (49999,24999), (99999/2,24999), (99999/2,24999). Recomputed its exact uncut vol […]
- ¶10: For reproduction of the marginal calculation: use signed planar coordinates, all step-31 outer parameters and its radial fibre table. Generate the rational polygons of each fibre regime as in steps 27–31. Split into quadrants, project their vertices by the radial linear form \(119|x|/100+81|y|/100\), and split at all such vertex values within that regime. In each interval [l,r] […]
- ¶12: Use center \(c=409/1000\), q=1200, integer scale K=2000000000. Define \[ B_j=\sum_{\ell=-1}^1 M(\max(0,c-j/q+\ell),\min(1,c+j/q+\ell)),\quad 0\le j\le q/2, \] where empty intervals contribute zero. These are the unnormalized masses with toroidal distance at most j/q. The boundary has zero mass. Let \(w_0=0\) and \(w_j=\lfloor K(B_j-B_{j-1})/V\rfloor\) for \(1\le j\le600\). Thus […]
- ¶13: Initialize the integer vector p^(0)=[K], then iterate \[ p^{(r+1)}_j=\left\lfloor\frac{\sum_i p^{(r)}_i w_{j-i}}K\right\rfloor \] with zero outside each vector. By induction \(p^{(r)}_j/K\) is a lower bound on the probability that r independent rounded-up distances sum to j. All entries nonnegative; each total sum is at most K. The actual executed convolution used numpy int64 a […]
- ¶14: Exploration: denominator-600 bins with K=1e9, scanning m=1,...,200, gave best certified C≈2.18863201348 at m=80, P>=.844222718. The finer denominator-1200 calculation with K=2e9 scanned m=1,...,110 and gave the reported best at m=74. Other parameters not globally optimized. The original center was suggested by a denominator-20000 vertical midpoint scan on the step-30 fibre tabl […]
- ¶17: In the lower band use horizontal potential \(f=\exp(g(a))\), and in the upper use \(\exp(g(2a-b))\). They satisfy the difference-square hypothesis of step 29. Apply its bounded gluing lemma with the two outer intervals. For same-regime unshifted APs it gives a gap controlling vertical squared distance plus outer weight times the horizontal weighted gap; for lower intervals the  […]
- ¶18: Use the same midpoint-dependent ellipsoid count and bounded-potential shell argument of step 29 in dimension 223, tensoring k copies of the amplified block of actual volume W>=W0. The log determinant condition and Markov allow a typical determinant product >=exp(-O(k)); Chebyshev concentrates the potential sum on an interval O(sqrt(k)). A shell of width w~k N^{-2/(223k)} has ma […]

## 33. Research step 33 — affine concentration profiles; strict improvement and an iterable branch

[Comment 7226413045](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226413045) · 9170 UTF-16 code units · body checksum FNV-1a-32 `f86d3129` · direct curated source: no.

Sections: 1. Affine radius amplification · 2. Executed exact arithmetic · 3. An iterable branch (79 dimensions) · 4. Infinite strictly improving sequence along the iterable branch · 5. Additional exploratory work and limitations

- ¶2: **Analytical candidates, not Lean-verified.** Let \(V=V_{31}\) be the exact volume of the step-31 3D block. A 91-dimensional block has volume at least \[ W_{33}V^{30},\qquad W_{33}=2624972142211/4368000000000=0.6009551607625916\ldots. \] By the transfer of steps 29 and 32, \[ r_3(N)\gg N(\ln N)^{1/4}\exp(-C_{33}\sqrt{\ln N}),\qquad C_{33}=2\sqrt{\frac2{91}\bigl(30\ln(1/V)+\ln(1 […]
- ¶5: The normalized multiplier for volume is \[ W(m,A,B)=\int_0^{1/2}P_m(A+Bs)\,ds+ \int_0^{1/4}P_m(1/2-2A-2Bt)\,dt. \] For B>0, if \(I_m(r)=\int_0^r P_m(u)\,du\) with zero extension below zero, this equals \[ \frac{I_m(A+B/2)-I_m(A)+\frac12[I_m(1/2-2A)-I_m(1/2-2A-B/2)]}{B}. \] Select m=30, A=303/2000, B=91/1000. The exact lower certificate below gives \(W(m,A,B)\ge W_{33}\).
- ¶7: Independently rebuilt the step-28, 30 and 31 radial tables (using corrected H arrays from step 31). For each table interval generated rational polygons via the published halfplanes or LP trapezoids; wrapped vertical translations, clipped into sign quadrants, and split at projected vertex radii. The area polynomial on each radial segment [a,b] was reconstructed from exact clippe […]
- ¶8: Reconstructed the step-32 discrete histogram at q=1200, K=2000000000 using floor of K times each exact rounded-up distance bin probability. The sum is 1999999745; the first ten entries match step 32 exactly. Convolved using numpy int64 with floor division by K at each step; the bound K²<2^63-1 prevents overflow. The 74-fold cumulative entry at 14800 again equals 1686929186, rep […]
- ¶9: Let \(p^{(m)}_j\) be the resulting integer mass vector and \(C_j=\sum_{i\le j}p^{(m)}_i\), extended by zero below zero and by its final sum above the support. Then the lower step-function bound is \(\underline P_m(r)=C_{\lfloor mq r\rfloor}/K\), since true distance sum is no greater than the rounded-up distance sum (threshold equality is null). Integrate this step function exac […]
- ¶11: Choose m=26,A=148/1000,B=115/1000. The same exact CDF integration yields \[ W(26,A,B)\ge W_{\rm it}=409208778481/690000000000=0.5930562006971014\ldots. \] The 79-dimensional block has certified leading constant \(2\sqrt{\frac2{79}(26\ln(1/V)+\ln(1/W_{\rm it}))}=2.1879325166616588\ldots\). Slightly weaker than the 91D bound, but it has a new concentrated outer coordinate. To cer […]
- ¶13: General refinement of step 32: if a fixed admissible block has normalized density \(\rho<2/3\) and some coordinate with mean toroidal distance <1/6, choose any \(h\) with \(\max(\rho,1/2)<h<2/3\). Use m copies with the constant-radius E_m(1/6) fibres, lower band (0,1/2), upper (1/2,h). Upward shifts are excluded by the same argument because h<3/4; bounded gluing and log-integra […]
- ¶15: A scrambled Sobol sample of size 2^18 (seed 42) yielded 43411 accepted points of the step-31 block. Scanned integer characters with coefficients -4,...,4, excluding zero and one of each sign pair: original vertical coordinate was best (estimated mean .15450); first and second horizontal coordinate best means .17229 and .17915. This is not a proof about all characters. A discret […]

## 34. Research step 34 — adaptive concentration centers and finer exact convolution

[Comment 7226509816](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226509816) · 8173 UTF-16 code units · body checksum FNV-1a-32 `7a871bfe` · direct curated source: no.

Sections: 1. Adaptive centers · 2. Exact executed arithmetic · 3. Exploration and limitations

- ¶2: Analytical candidate, not Lean-verified or independently reviewed. Starting with the exact step-31 volume V, construct an 85-dimensional block of volume at least \(W_{34}V^{28}\), where \[ W_{34}=\frac{1714258710607}{2856000000000}=0.6002306409688375\ldots. \] Consequently, by the bounded gluing and transfer of steps 29, 32 and 33, \[ r_3(N)\gg N(\ln N)^{1/4}\exp(-C_{34}\sqrt{\ […]
- ¶4: For each selected-coordinate center c define E_m(r,c) as in step 33 (translate each of m copies by -c in its selected coordinate and retain the sum of signed absolute distances < mr). Use the outer two-band geometry of step 33, with m=28, \[ A=1447/9600,\quad B=153/1600,\quad L(s)=A+Bs,\quad H(t)=1/2-2A-2Bt. \] The lower band is (0,1/2), upper (1/2,3/4). The upper horizontal fi […]
- ¶6: To handle the varying center in the potential, subdivide both vertical bands at the inverse images of the four center switch radii. Within each resulting interval the horizontal potential is the sum of the 28 fixed translated base potentials, evaluated directly or on the affine doubling image, and exponentiated as in step 32. Apply the bounded gluing lemma of step 29 to these f […]
- ¶8: Independently reconstructed the complete radial fibre table of step 31, including step-30 replacements and the three piecewise-linear LP blocks with corrected H arrays. For each radial interval, generate the rational polygons of the chosen planar block (step 30 halfplanes or step 31 profile trapezoids), wrap translated y into signed representatives, split by quadrants, and clip […]
- ¶9: For the improved calculation use q=4800, K=2000000000. For each of the five centers c compute \[ B_j(c)=\sum_{\ell=-1}^1 M(\max(0,c-j/q+\ell),\min(1,c+j/q+\ell)),\quad w_j(c)=\lfloor K(B_j(c)-B_{j-1}(c))/V\rfloor \] for 1<=j<=2400, with w_0=0 and empty intervals contributing zero. Initialize p^(0)=[K] and iterate the exact integer convolution and floor division of step 32, with […]
- ¶10: For m=28 form the integer envelope C_j=max_c sum_{i<=j}p^(28)_i(c). Its associated step function C_floor(mqr)/K lower bounds the probability of the selected fixed center in each of the five regimes above. Indeed rounded-up grid distance dominates true distance; equality with the threshold is a null event. Define its exact primitive for x=mqr, j=floor(x): \[ I(r)=\frac{\sum_{i=0 […]
- ¶12: At q=1200 tested 15 centers .375 through .445 in increments .005, m=24,...,36, and optimized affine A,B against the certified CDF envelope. Best approximate C≈2.18789598. Tested shortening upper band to h<1/4 while freeing lower fibres for s>2h (no lower endpoint there can participate in an upward shift), with concave one-kink lower profiles and H(t)=1/2-2L(t). Differential evo […]

## 35. Research step 35 — jointly optimize the seed and concentration amplifier

[Comment 7226575094](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226575094) · 7918 UTF-16 code units · body checksum FNV-1a-32 `22a25d0b` · direct curated source: no.

Sections: 1. Geometry and rational parameters · 2. Executed rational and numerical calculations · 3. Variational principle for further research

- ¶2: **Analytical candidate, not Lean-verified.** A 67-dimensional block has volume at least \(W_* V_*^{22}\), where the exact seed volume is \[ V_*=\frac{24268445405487664948720716129971141472229968966453020178675393734054499049280211934076432885025028782849922164495894911930256370697}{1466092651291197883841868502221262182258009235890538208712821531148934562828694419513224098370948 […]
- ¶6: Independently reconstructed all step-31 radial polygons in Python, using Fraction throughout. For each radius regime, clip to signed representatives and quadrants, split at projected vertex radii, and form the quadratic area polynomial from exact areas u,v,w at l,(l+r)/2,r as u+(4v-3u-w)t+2(u+w-2v)t^2, t=(R-l)/(r-l). There were 129 segments before extending the final constant s […]
- ¶7: The outer vertical marginal M(a,b) was computed by intersecting [a,b] with the four affine pieces of the vertical radius profile and evaluating differences of the exact radial-area primitive divided by the affine slope (step 32). For q=9600, K=2000000000, form rounded-up distance histogram \[ B_j=\sum_{i=-1}^1 M(\max(0,c-j/q+i),\min(1,c+j/q+i)),\quad w_j=\left\lfloor K(B_j-B_{j […]
- ¶8: Exploratory optimization used floating FFT powers of rounded-distance midpoint distributions (not rigorous) and Nelder–Mead on the six parameters of seed and amplifier at fixed m. The first scan used q=600 and m in {20,24,26,28,30,32,36,40}; the best objective near m=24 had A+B/2 close to the artificial .66 cutoff. The fixed candidate A=.1654,B=.989,C0=.491,a=.1503,b=.0986,c=.4 […]

## 36. Research step 36 — unbiased stochastic rounding with a second-order rigorous error

[Comment 7226614977](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226614977) · 5596 UTF-16 code units · body checksum FNV-1a-32 `88956024` · direct curated source: no.

Sections: 1. Unbiased rounding lemma · 2. Application to the amplifier · 3. Executed exact arithmetic

- ¶2: **Analytical candidate, not Lean-verified.** Keep the entire fixed 67-dimensional geometry of step 35, including its exact seed volume V_*, m=22, center c=4073/10000 and amplifier parameters a=14917/100000, b=21/200. Independently reconstructed the seed's rational polygons and integrated its marginal, obtaining exactly the V_* fraction in step 35. A new lower bound for the mult […]
- ¶4: For any real threshold k, the conditional Jensen gap for the convex hinge (k-T_m)_+ is nonnegative. If S_m<=k, it equals E[(T_m-k)_+ | X_1,...,X_m]; if S_m>=k, it equals E[(k-T_m)_+ | X_1,...,X_m]. In either case the conditional gap is at most the integral of exp(-2q²t²/m) from |k-S_m| to infinity, by the tail integral formula. Integrate against the bounded density of S_m and u […]
- ¶8: Convolve the integer histogram m=22 times starting with p=[K], floor-dividing by K at each iteration. The executed calculation used numpy int64; total mass before each division is at most K²=4e18<2^63-1, so no overflow is possible. Truncate after each convolution to indices 0,...,ceil(m*q*.22)=11616. This cannot affect lower indices and G(j/(mq))=0 beyond the retained range. Fi […]

## 37. Research step 37 — radius-adaptive seed geometries, not just adaptive centers

[Comment 7226681937](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226681937) · 7499 UTF-16 code units · body checksum FNV-1a-32 `dbb7c619` · direct curated source: no.

Sections: 1. Geometry · 2. Exact arithmetic executed · 3. Exploration and variational meaning

- ¶2: **Analytical candidate, not Lean-verified.** Keep the dimension 67 and the outer amplifier of step 35: m=22, a=14917/100000, b=21/200. Write V_* for the exact seed volume from step 35. The new block has volume at least \[ V_*^{22} W_{37},\qquad W_{37}=\frac{303205440649}{500000000000}=0.606410881298. \] This is strictly greater than the step-36 bound \(V_*^{22}W_{36}\); the com […]
- ¶5: The outer upward-wrap exclusion of step 33 does not require the same seed or translation in every fibre. In signed representatives, the selected coordinates of actual lower endpoints and the doubled-and-shifted upper midpoint satisfy their respective radius bounds. The horizontal equation would put the sum of endpoint vectors minus midpoint image in the half-integer coset in al […]
- ¶7: For each new seed substitute its A,B,C_0 into the four affine profiles, giving a rational piecewise quadratic vertical marginal f_i(s). Let V_i be its exact integral. Approximate V_i in table order: .16503527328437878, .1653434675428938, .16552948667736198, .16559825605311454, .16561523759438734.
- ¶8: Use the step-36 unbiased rounding lemma with q=2400, K=2000000000. Fold f_i to distance x from c_i, using s=c_i+j±x (j=-1,0,1), restricting x to [0,1/2]. For each quadratic piece and grid cell [k/q,(k+1)/q], compute the exact mass p and first moment mu of its intersection. Add q*mu-k*p to stochastic rounded mass at k+1, and (k+1)*p-q*mu to mass at k. Each contribution is nonneg […]
- ¶9: Write I_i(r) for the primitive of the resulting step-function CDF of the stochastic rounded average, calculated exactly from cumulative masses C_j=sum_{k<=j}p_k: \[ I_i(r)=\frac{\sum_{k<j}C_k+(mq r-j)C_j}{mqK},\qquad j=\lfloor mq r\rfloor . \] For an interval [l,u] the nonnegative functional \((u-x)_+-(l-x)_+\) permits use of these lower masses. The step-36 rounding lemma and M […]
- ¶10: Intersect each table interval with the two radial windows [a,a+b/2] and [1/2-2a-b/2,1/2-2a], weighted respectively 1/b and 1/(2b). For each nonempty intersection use the preceding lower integral, multiply by its window weight and (V_i/V_*)^22, sum the two contributions for each seed, and round DOWN to denominator 10^12. The exact executed numerator lower bounds in table order a […]

## 38. Research step 38 — reduce amplifier dimension, reoptimize adaptive seeds, and sharpen rounding error

[Comment 7226746698](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226746698) · 7815 UTF-16 code units · body checksum FNV-1a-32 `ab848f65` · direct curated source: no.

Sections: 1. Geometry · 2. Sharper uniform error bound · 3. Exact calculation executed in this turn · 4. Executed exploration

- ¶2: **Analytical candidate, not Lean-verified.** Write V_* for the exact reference seed volume of step 35. A new 52-dimensional block has volume at least \[ W_{38}V_*^{17},\quad W_{38}=594253924509/1000000000000. \] By the bounded gluing and transfer of steps 29, 32 and 37, \[ r_3(N)\gg N(\ln N)^{1/4}e^{-C_{38}\sqrt{\ln N}},\qquad C_{38}=2\sqrt{\frac{2}{52}(17\ln(1/V_*)+\ln(1/W_{38 […]
- ¶5: All terminating decimals are exact rationals. For each seed, with D=1/2-A-C_0/2+B/2, explicitly checked A>0, B>0, 0<(1-2A-C_0)/(4B)<1/4, 1/4<D/(2B)<1/2, D<=1-2A, 1-2A-B/2>0, A+B/2<1. All checks passed with Fraction. Thus the upward-wrap exclusions for each seed are unchanged. The amplifier excludes upward wraps by its unchanged radius identity as in step 37; mixed endpoints can […]
- ¶7: For every planar polygon family in the full radial table (including its LP trapezoids), computed its total uncut area using rational shoelace after wrapping; the maximum is exactly M0=10829/36600. Every weighted diamond intersection thus has area at most M0. Consequently the unnormalized vertical marginal of every seed is bounded by M0, including upper fibres since the affine d […]
- ¶10: Generate polygons using the halfplanes and trapezoids documented in steps 30–31, wrap the translated vertical coordinate using shifts -1,0,1, split in sign quadrants, and project vertices with 119|x|/100+81|y|/100. On each radial interval split at all projected vertices, evaluate clipped polygon area at endpoints and midpoint using rational clipping and shoelace. Interpolate th […]
- ¶11: For each of the five new seeds, fold each vertical polynomial piece to distance x in [0,1/2] via s=c+j±x, j=-1,0,1. Split at the q=2400 grid. For mass p and first moment mu in cell [k/q,(k+1)/q], add q mu-k p to rounded mass at k+1 and (k+1)p-q mu at k. Checked both nonnegative and total mass exactly V_i for every seed. Set w_j=floor(K times rounded mass / V_i), K=2000000000. T […]
- ¶12: Compute 17 exact integer convolutions with floor division by K after each, starting [K], using numpy int64. Truncate to index ceil(17*2400*.23)=9384. Higher indices cannot influence lower ones, and all required radii are <.213. The total nonnegative mass before division is <=K²<2^63-1, proving no overflow. Compute I_i via exact cumulative-prefix formula of step 37. Intersect ea […]
- ¶14: Reconstructed the same radial polygons in floating point for candidate generation, sampling radial area on 20000 midpoint cells and vertical density on 24000 midpoint cells. Stochastic-rounding FFT exploration used q=1200. Tested heterogeneous products of the five step-37 seeds: for each original radial interval, evaluated every pair of seed types and all integer multiplicities […]
- ¶15: Next scanned m=12,...,36, optimizing the outer affine profiles via Nelder–Mead on the integrated pointwise envelope of the five homogeneous FFT CDFs. Best approximate candidate at m=17 (C≈2.18725212; the envelope interpolation is not a certificate). Selected rational a,b and four radius switches above. With the unchanged five step-37 seeds, the exact procedure already gives W=1 […]
- ¶16: No globally optimal dimension/profile claim, no successful shared-reservoir construction or exponent improvement. No standalone script committed; no independent review of the whole proof, Lean verification or scientific priority audit. Preserve the verified checkpoint and keep issue open.

## 39. Research step 39 — asymmetric gauge concentration and a non-half-integer affine shift

[Comment 7226793815](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226793815) · 7877 UTF-16 code units · body checksum FNV-1a-32 `95ac606f` · direct curated source: no.

Sections: 1. Asymmetric gauge lemma · 2. Explicit parameters · 3. Exact executed certificate · 4. Exploration and limitations

- ¶2: **Analytical candidate, not Lean-verified.** Retain the 52-dimensional amplifier (m=17) and the outer radial profiles of step 38. Write V_* for the exact reference volume of step 35. The following new block has volume at least \[ V_*^{17}W_{39},\qquad W_{39}=\frac{120577429219}{200000000000}=0.602887146095. \] The rational comparison \(W_{39}>594253924509/10^{12}=W_{38}\) was e […]
- ¶7: Use beta=13/40 for all selected coordinates, m=17, a=5757/40000, b=2729/20000 as in step 38, and the profiles L(s)=a+bs and H(t)=1/2-2a-2bt. Both radial ranges are [.143925,.21215]. The following table specifies exact terminating rational numbers A,B,C_0,c for the seed (full step-31 radial table extended to radius 1, as in step 35): | interval | A | B | C_0 | c | |---|---:|---: […]
- ¶10: Reconstructed the exact step-28, 30 and 31 radial table in Python, including corrected H arrays; 129 quadratic radial segments and 297 vertical pieces for the reference seed yielded exactly the published V_* fraction from step 35. Verified the three LP finite inequalities independently with Fraction: maxima in units of 1/100000 for lower-lower/mixed respectively (49999,24999),  […]
- ¶11: The normalized asymmetric cost density for a seed of volume V_i is bounded by 2M0/V_i: at cost x in (0,1/2) its two inverse branches in the original vertical coordinate are s=c+j+2 beta x and s=c+j-2(1-beta)x, with absolute Jacobians 2 beta and 2(1-beta), summing to 2. Thus the error bound of step 38 is unchanged. In particular \(\int_l^r P_i(u)du\ge I_i(r)-I_i(l)-M_0/(V_i q^2) […]
- ¶12: Use grid q=2400, K=2000000000. For each exact vertical polynomial piece, each branch s=c+j+d x, j=-1,0,1, d=2 beta or -2(1-beta), and each cost cell [k/q,(k+1)/q], intersect with the piece's support and [0,1/2]. Integrate the vertical polynomial over the corresponding s interval to obtain mass p and first s-moment M. The cost moment is mu=(M-(c+j)p)/d (the oriented d is used ev […]
- ¶13: Compute 17 integer convolutions with floor division by K after each, starting [K], numpy int64. Truncate to indices 0,...,9384 = ceil(m*q*.23), since no high index contributes to a lower one and all queried radii <=.21215. No overflow: nonnegative total before division <=K²=4e18<2^63-1. For a query radius r set x=mqr, j=floor(x), and use \[ I_i(r)=\frac{\sum_{k=0}^j(x-k)p_k}{mq […]
- ¶15: Exploration used 16000 vertical midpoint samples of the reconstructed piecewise quadratic radial area, stochastic-rounded midpoint FFT at q=1000, m=17, the five fixed radial intervals and Nelder-Mead optimization of the four seed parameters per interval. Tested beta=.20,.25,.30,.325,.35,.375,.40,.425,.45,.48,.50,.52,.55,.60. The best approximate total multiplier was .6029288403 […]

## 40. Research step 40 — a second concentration level and parallel amplification by separating codes

[Comment 7226857745](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226857745) · 11050 UTF-16 code units · body checksum FNV-1a-32 `573803c0` · direct curated source: no.

Sections: 1. A certified stochastic lower measure from the step-39 contributions · 2. Exact moments and repeat amplification · 3. Parallel shared-reservoir amplification

- ¶2: **Analytical candidate, not Lean-verified.** Let \(V_0=W_{39}V_*^{17}\), \(W_{39}=120577429219/200000000000\), with reference \(V_*\) from step 35. A new fixed block of dimension 233429 has volume at least \((127/200)V_0^{4489}\). By the bounded gluing and transfer of steps 29, 32 and 39, \[ r_3(N)\gg N(\ln N)^{1/4}e^{-C_{40}\sqrt{\ln N}},\quad C_{40}=2\sqrt{\frac{2}{233429}\le […]
- ¶4: Use the five step-39 radial intervals with endpoints r=(.143925,.16295,.17405,.18670,.19860,.21215) and certified integer contributions n=(113920608307,93083724297,122850810572,125236800420,147795202499), normalized by \(V_*^{17}/10^{12}\). Their sum is K=602887146095. In each radial interval the fibre volume is nondecreasing in r (the seed and gauge are fixed there). Lower and […]
- ¶7: Executed Python Fraction arithmetic gives \[ \mu=868736778808071/5264892869418416,\quad \sigma^2=1492848349507181811290963220519/138595484632264409952630399745280. \] The exact absolute centered third moment was evaluated by integrating \(|x-\mu|^3\) on each uniform interval. For a component [l,h] the integral is \(((h-\mu)_+^4+(\mu-l)_+^4-(l-\mu)_+^4-(\mu-h)_+^4)/4\); multiply […]
- ¶9: A general construction for a fixed number k>=2 of extra vertical coordinates. Use vertical box (0,3/4)^k, each coordinate divided at 1/2, giving labels \(\ell\in\{0,1\}^k\). Omit the seams. Set m=1000000 k and assign each label a binary codeword of length m. Require for every ordered triple (x,z,y) of labels with y distinct from BOTH x,z (allow x=z) that the set \[ J(x,z,y)=\{i […]
- ¶10: Take the product of m copies of T52, translated by -1/2 in each selected coordinate, and retain E satisfying for every such J the sum of costs \(g_{1/3}(v_i)\) over J strictly less than |J|/6. Under the dominated auxiliary product distribution of Section 1, X in [0,3/8] has mean gap >1/625. For |J|>=m/10, Hoeffding gives failure probability <= exp[-2(m/10)(1/625)^2/(3/8)^2] < e […]
- ¶11: For the remaining modular APs generalize the step-29 gluing with vertical vector s. On each rectangular label interval I=product(l_j,r_j) take \(w_I(s)=\prod_j(s_j-l_j)^2(r_j-s_j)^2\); take horizontal potential f_I=exp(sum of the translated seed potentials evaluated on the corresponding affine images). Then \(F=M\sum_j s_j+K\|s\|_2^2+w_I(s)f_I(a)\). For unshifted same-label APs […]

## 41. Research step 41 — refined dominated mixture and exact NTT convolution at the second amplification level

[Comment 7226912307](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7226912307) · 9246 UTF-16 code units · body checksum FNV-1a-32 `4e806c4b` · direct curated source: no.

Sections: 1. Reproduce step 39 and refine its dominating law without losing volume · 2. Exact fast convolution · 3. New block and exact volume · 4. Other executed calculations, status

- ¶4: Reconstructed the full radial table (step 28, nine step-30 replacements, three step-31 LP trapezoid blocks using corrected H arrays, final regime extended to radius 1). Used Python Fraction rational halfplane clipping, wrapping, quadrant splitting, projected vertex knots, and exact quadratic interpolation of clipped areas. This gave 129 radial segments and maximum full planar a […]
- ¶5: Let r=(.143925,.16295,.17405,.18670,.19860,.21215), a=5757/40000, b=2729/20000 (step 39). Each coarse interval is split into 16 equal rational subintervals [l,u]. For seed i let I_i denote the exact primitive of its stochastic-rounded CDF lower bound, as in step 39. The nonnegative integer certificate for the subinterval is \[ n_{i,j}=\left\lfloor10^{12}\max\left(0,\frac{3}{2b} […]
- ¶6: For convenience in applying the bounded-density stochastic rounding lemma, replace each residual atom at x by a uniform component on [x,x+1/1000]. This only enlarges costs, so stochastic domination remains true. Let Y be the resulting mixture supported on [0,.376]. Its mean is slightly larger than the atom-mixture mean (increase exactly sum(d_i)/(2000 K0)). The exact maximum de […]
- ¶8: Use q=960, K=10^9. For each uniform component and each grid cell, integrate its probability mass p and first moment mu exactly (for uniform density, mu=p times the midpoint of the intersection). Add (j+1)p-q mu to rounded mass at j and q mu-jp at j+1. This is unbiased stochastic rounding as in step 36. Assert nonnegative masses with exact total one, and floor K times each round […]
- ¶9: Compute its 520-fold probability lower vector by binary exponentiation, where each multiplication is exact convolution followed by floor division by K and truncation at index 114816=ceil(520*960*.23). Truncation is safe because all support indices are nonnegative and all queried radii are <.175. For every convolution the total before division is at most K²=10^18. Use NTT with p […]
- ¶12: Use the two-band geometry of steps 33 and 39, on 520 copies of the 52-dimensional block. Translate selected outer coordinates by -1/2, use gauge beta=1/3 and reflected affine pullback in the upper band. Outer profiles L(s)=A+Bs, H(t)=1/2-2A-2Bt for s in (0,1/2), t in (0,1/4). Exact parameters: \[ A=162927/10^6,\qquad B=561/25000. \] All radii positive; upward-wrap contradiction […]
- ¶13: For the exact convolution lower vector p define C_j=sum_{i<=j} p_i and I(r)=(sum_{k<j} C_k+(520 q r-j)C_j)/(520 q K), j=floor(520 q r). This is the integral of the lower stochastic-rounded CDF. The integrated true probability differs in the adverse direction only at positive hinges, by step 36 with density bound M_Y. Therefore the normalized volume is bounded below by \[ \frac{ […]
- ¶14: To certify comparison without raising giant fractions to giant powers, check .55^52<V0<.551^52, W41/.551>1.09, (127/200)/.55<1.16, 1.09^8>1.16 and 233429>8*27041. All executed exact rational checks returned true. With rho=V0^(1/52), these imply log(W41/rho)/27041 > log((127/200)/rho)/233429, i.e. strict improvement over step 40's certified normalized density.
- ¶16: Compared subdivision counts 1,2,4,8,16,32,64, using exact masses and moment calculations. The 16-subinterval choice balanced finer monotone domination against the accumulated rounding error; no optimality claim. A separate exact Berry–Esseen/normal Taylor lower-bound calculation for 900 copies with A=.16432,B=.01410 gave W>=618217429/1e9 and C≈2.18674305995, already improving s […]

## 42. Research step 42 — reoptimize the first-level geometry and reamplify; small-k obstruction for the common code reservoir

[Comment 7227016875](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227016875) · 8071 UTF-16 code units · body checksum FNV-1a-32 `5184e351` · direct curated source: yes.

Sections: 1. Revised first-level certificate · 2. New dominating cost mixture and second amplification · 3. Actual exploration · 4. A small-k limitation of step-40's common code reservoir

- ¶2: **Analytical candidate, not Lean-verified.** Retain the five exact 3D seed geometries, centers and asymmetric gauge beta=13/40 of step 39. Let V_* be the reference step-35 volume. A revised 52D block has certified volume \[ V_1=W_1 V_*^{17},\quad W_1=603033871497/10^{12}, \quad 2\sqrt{(2/52)\ln(1/V_1)}\approx2.186739065720854. \] This already strictly improves the 27041D certif […]
- ¶4: Reuse the exact step-39 seed volume ratios and rounded-CDF primitives in the Python session from step 41. No fresh reconstruction of polygons or seed convolutions in this step. The previous second-level NTT vector's total 999424279 and checkpoint entries 218193676,712285530,926049975 were inspected and matched the previous recorded values; this is not an independent rerun of st […]
- ¶6: For each interval [l,r] use the exact existing lower mass formula of step 39 with new b, namely \[ \max(0,\frac{3}{2b}(V_i/V_*)^{17}(I_i(r)-I_i(l)-M_0/(V_i\,2400^2))). \] Round down to denominator 10^12. Exact Fraction computation returned numerators [99617739988,114949756619,119366502831,127482610702,141617261357]. Their sum equals 603033871497. With unchanged old switches the […]
- ¶9: On each of the five new intervals subdivide into 16 equal rational pieces, evaluate the above lower mass formula and floor to denominator 10^12. The row sums are [99566252848,114896428059,119312482641,127428329020,141562901837]. The residuals relative to the coarse certificate are [51487140,53328560,54020190,54281682,54359520]. Use exactly the domination argument of steps 40–41 […]
- ¶10: Select outer profiles A+Bs and 1/2-2A-2Bt with A=13117/80000, B=649/40000. These are positive throughout. The reflected asymmetric amplifier of step 39 applies with beta=1/3, center 1/2. Use the integral I of the lower rounded CDF and subtract the step-36 error 3 M_Y/(4Bq²). The exact executed expression \[ \frac{I(A+B/2)-I(A)+(I(1/2-2A)-I(1/2-2A-B/2))/2}{B}-\frac{3M_Y}{4Bq^2}  […]
- ¶12: Tested a 24-cell continuous piecewise-linear outer profile on the step-41 second-level distribution, enforcing all pair-node LL midpoint inequalities and optimizing the smoothed CDF by SLSQP. It returned essentially the affine profile, approximate objective gain 1.21e-7, not certified and not used. Optimized the asymmetry and center for the approximate step-39 outer coordinate  […]
- ¶14: For the full vertical box (0,3/4)^k, 2<=k<=5, any binary code and common E using all step-40 witness constraints necessarily have k disjoint witness subsets. Proof: on labels y_i=e_i choose an orientation of the complete graph on k vertices with outdegree at most 2 (restrict the regular cyclic tournament on 5 vertices). For each i let the two endpoint labels be the unit labels  […]

## 43. Research step 43 — change direction: weighted carry-cover reduction for the exponent, not another leading-constant optimization

[Comment 7227104681](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227104681) · 6380 UTF-16 code units · body checksum FNV-1a-32 `7c47e5d3` · direct curated source: no.

Sections: 1. Direct digit/carry transfer · 2. Quantitative escape criterion · 3. Deterministic sparse-carry elimination · 4. Executed finite experiments (Python, exact integer arithmetic) · 5. Explicit counterexample to replacing the sphere by a full digit histogram

- ¶2: Freeze the step-42 analytical certificate. Goal is now a qualitative change of exponent, not small changes in C. No improvement to the asymptotic bound is claimed here.
- ¶7: For fixed 0<a<1, choose B_d=ceil(exp(d^a)). Suppose for all sufficiently large d we construct a zero-carry-AP-free S_d with \[ |S_d|\ge B_d^d e^{-O(d^a)},\qquad K_{\rm eff}(S_d)\le e^{O(d^a)}. \] Then the transfer proves \[ r_3(N)\ge N\exp[-O((\ln N)^{a/(1+a)})]. \] Initially for N=B_d^d by the preceding inequality; all N follow by monotonicity, since ln(B_{d+1}^{d+1})-ln(B_d^d […]
- ¶9: Let p>d be prime. For t>=1 prescribe t digit checksums whose discrepancy on an AP is the t-vector (sum_i i^j c_i mod p)_{0<=j<t}, by the same recurrence for digit weights. A nonzero c supported on at most t positions cannot be in the kernel: the first s rows of the moment matrix restricted to its s distinct indices form an invertible Vandermonde matrix over F_p. After these che […]
- ¶11: For each (B,d) below enumerate all B^d numbers, choose the most populated centred squared digit-norm shell (ties by smallest norm), enumerate all increasing APs x<y<z by z=2y-x and membership lookup, and recover each carry via the exact recurrence. In every enumerated AP asserted nonzero carry and c_d=0. For each signature choose the smallest of its three role sets as an explic […]
- ¶13: For every odd B>=3 put h=(B+1)/2. The three base-B three-digit strings (0,h,1),(1,0,h),(1,h,0), read most significant digit first, form a nontrivial AP: endpoint sum minus twice midpoint equals (B-1)(2h-(B+1))=0. For even B>=4 put h=B/2+1; strings (0,1,h),(0,h,1),(1,0,h) form an AP by the identity (B-1)(B+2-2h)=0. All three have identical digit histograms, hence identical sums  […]

## 44. Research step 44 — exponential obstruction to separable digit checks, and a nonseparable check that defeats its witness family

[Comment 7227168694](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227168694) · 8832 UTF-16 code units · body checksum FNV-1a-32 `503b6b6e` · direct curated source: no.

Sections: 1. Local AP gadget and involution · 2. Orbit counting: exponential lower bound for the weighted cover cost · 3. Block-separable extension · 4. A nonseparable quadratic checksum defeats all the above pair-gadget APs · 5. Executed exact finite checks

- ¶2: Freeze step 42 as best analytical bound. No new asymptotic lower bound in this step. The aim is to identify a genuine structural restriction on the weighted carry-cover criterion of step 43, and a way to escape that restriction.
- ¶9: At most R_0*2^n/L orientation vectors lie in fibres of size <2^n/L, for any L>0. Take L=4R_0/delta. Conditional and unconditional probability of such a small fibre is <=delta/4. Together with the ineligibility estimate, at least |S|/2 points of S have n>=m-t and at least 2^{m-t}/L-1 nonempty zero-sum subsets. Each gives a constructed AP inside S, by equality of the joint statis […]
- ¶10: In particular for fixed 0<a<1, even B with ln B=Theta(d^a), delta>=exp(-O(d^a)) and |G|<=exp(O(d^a)), a sufficiently large constant t satisfies the ineligibility condition. Then \[ K_{\rm eff}(S)\ge\exp((\ln2)d/2-O(d^a)). \] This contradicts the sufficient condition K_eff<=exp(O(d^a)) of step 43 for this restricted construction class. The conclusion is not a bound for arbitrary […]
- ¶12: If H is a sum of arbitrary functions of consecutive disjoint digit blocks, choose a gadget at the boundary between blocks 1 and 2, between blocks 3 and 4, etc. These gadgets modify one digit per participating block, and no block is used twice. Freeze all remaining digits; pair eligibility and orbit independence are unchanged under the uniform digit law. The H-increments for the […]
- ¶14: For the original pairs (2j,2j+1) define the integer statistic \[ Q_{\rm cross}(y)=\sum_{j=0}^{m-1}(2y_{2j}-(B-1))(2y_{2j+1}-(B-1)). \] It has at most 2m(B-1)^2+1 possible values. Suppose a gadget AP from Section 1 with nonempty J lies in one squared-norm shell. Write V_j=2v_j-(B-1). The norm difference between z and x is sum_{j in J}(-4e_j V_j+4), hence equality forces sum_{j i […]
- ¶16: Python checked all eligible two-digit pairs for even B=2,4,...,100 (169150 cases), asserting R reverses sign and is involutive, integer AP identity, and reversal of the increments for squared norm and independently chosen random digit functions in the composite group Z/12Z (fixed seed 20261128). Exhaustive example B=4,d=8: largest centered squared-norm shell with tie by smalles […]

## 45. Research step 45 — autocorrelation APs, a cheap prime filter, and rank-weighted nonlinear carry-cover transfer

[Comment 7227241158](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227241158) · 7904 UTF-16 code units · body checksum FNV-1a-32 `b27224bb` · direct curated source: no.

Sections: 1. Explicit obstruction to all Toeplitz quadratic checks plus digit histograms · 2. Factorization bound: fixing the whole autocorrelation is too expensive · 3. Arithmetic restriction on APs with identical autocorrelation · 4. Rank-weighted transfer for nonlinear checks · 5. Executed finite tests (exact integer arithmetic, Python)

- ¶4: Let B≡4 mod 8, a=B/4 (odd), p(t)=a-t+3at², and P(t)=p(t)(1-t³). All six coefficients of P are odd and in [-(B-1),B-1], so they are valid centered digits u_i=2x_i-(B-1). Let P*(t)=t^5 P(1/t) be reversal. Since p(B)=3 p*(B) for the degree-two reciprocal p*, one has P(B)=-3P*(B). The four centered digit polynomials P,P*,-P*,-P yield four distinct integers in arithmetic progression […]
- ¶5: Executed Python checks for B=4,12,...,996 (125 bases), verifying exact AP, coefficient admissibility, identical histograms and all autocorrelations. At B=4,d=6 the AP is (630,1575,2520,3465) with A=(22,-11,10,-11,4,-3); at B=12 it is (381667,1122550,1863433,2604316). Independent exhaustive enumeration of all full centered autocorrelation fibres for (B,d)=(4,9) also found 8 incr […]
- ¶7: For even B every centered digit is nonzero. Thus for fixed d the polynomial P_x has nonzero constant and leading coefficients, degree n=d-1. Its full autocorrelation vector is equivalent to the product F(t)=P_x(t)P_x*(t), since t^{-n}F(t)=P_x(t)P_x(1/t). Fix F and consider reciprocal root orbits {r,1/r} among its nonzero complex roots. If r≠1/r, their multiplicities in F are eq […]
- ¶9: For N=B^d even, set U(x)=2x-(N-1)=P_x(B) and R(x)=P_x*(B), both nonzero odd integers of absolute value at most N-1. Equal full autocorrelations imply that K=U(x)R(x) is the same for all members. For a nontrivial AP x,y,z, their U values form an AP (u,u+h,u+2h). Let g=gcd(u,h)>0. Divide each U by g. The first two and last two resulting integers are relatively prime, and gcd of t […]
- ¶10: A cheap positive filter: restrict to U(x) prime in (N/2,N). For N≥8 three distinct such primes have product >(N/2)^3≥N²>|K|, so no nontrivial AP in this set has identical full autocorrelations. By the prime number theorem this filter has size ≫N/log N. Now choose its largest centered squared-norm shell S, of size ≫N/[log N (d(B-1)^2+1)], because there are at most d(B-1)^2+1 pos […]
- ¶12: Write A(x)=(A_1(x),...,A_{d-1}(x)) (the omitted A_0 is fixed on S). Let p be a prime >2d(B-1)^2. The absolute value of every integer coordinate difference is at most 2d(B-1)^2, so equality modulo p of all correlations implies exact equality. For each AP T=(x,y,z) in the prime-filtered shell define its discrepancy subspace W_T=span_Fp{A(x)-A(y), A(z)-A(y)}. The filter guarantees […]
- ¶13: Choose t independent uniform row vectors in F_p^{d-1}, and color each vertex by the t inner products with A(x). A triple is monochromatic exactly when all rows annihilate W_T; for any fixed W this event has probability p^{-t dim W}. Fix minimum covers for each W beforehand, delete their union for every annihilated W, and choose the largest remaining color class. Expected loss g […]
- ¶16: Separately enumerate primes U in (N/2,N) using SymPy, choose largest norm shell therein (ties by smallest norm), enumerate all increasing APs, canonicalize W by exact modular Gaussian elimination and accumulate role-set covers. Results (B,d; number of primes, shell energy, shell size,p; rank-0/1/2 AP counts; numbers of rank-0/1/2 distinct subspaces; summed explicit role-cover s […]

## 46. Research step 46 — adaptive partition envelopes: a constructive AP-free criterion and a quantitative obstruction

[Comment 7227385112](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227385112) · 10056 UTF-16 code units · body checksum FNV-1a-32 `f2d9f493` · direct curated source: no.

Sections: 1. Constructive envelope theorem · 2. Monotone-selection lemma (arbitrary partition family and offsets) · 3. A bound on each safe envelope level even with unbounded block lengths · 4. The obstruction is not a scarcity of safe partitions · 5. Executed finite computations (Python, exact integer arithmetic)

- ¶2: Freeze step 42 as the best analytical lower bound. This is a new class of nonseparable digit statistics, not a further optimization of C. No improvement of the exponent or numerical lower bound for general N is claimed.
- ¶9: Set eta=5d/B and independently transform W'_r=W_r-eta*1_{W_r>1/4}. The safe P has unchanged approximate score. Any partition containing an originally unsafe end weight loses at least eta, so its transformed score is strictly below that of P. Thus every transformed maximizing partition has all W'_r<=1/4. Applying the monotone-selection lemma to the transformed iid weights yields […]
- ¶11: The bound applies to arbitrary families of consecutive partitions and arbitrary fixed offsets lambda_P, NOT just additive penalties or dynamic-programming-compatible families.
- ¶13: Split S_f according to whether a safe active partition has all blocks of length <=L, or contains a block longer than L. For the first part, restrict the family to partitions of max length <=L; any such safe active partition remains maximizing in the restricted family. Apply Section 2 (if the restricted family is empty the first part is empty). For the second part sum the preced […]
- ¶15: For a digit with |u_i|/B<=1/2-2/B, every block ending at that digit is safe, since the lower digit tail has absolute value <=1/B. The probability p of this condition is at least 1/2-3/B, hence >=1/3 for B>=18. If the last digit satisfies the condition and each consecutive interval of L digits contains such an end digit, a safe partition with maximum length <=L exists (cut at al […]
- ¶18: For B=8,d=6 enumerate all 262144 digit vectors. Take all partitions with block length <=L and offsets -p per block, p an exact rational. Compute F by integer dynamic programming scaled by 16 B^{2L}, and a second DP restricted to safe blocks. Equality of these two maxima identifies safe active points. Also independently compute the existence of any safe partition by Boolean DP.  […]
- ¶19: Separate initial experiment with exact unnormalized block norm levels for B=4,d=8 (65536 numbers), using partitions P0=singletons, P1=(0,2,4,6,8), P2=(0,1,3,5,7,8), P3=(0,3,6,8), P4=(0,1,4,7,8), P5=(0,2,5,8). For each listed collection of partitions, grouped all numbers by their joint exact norms, counted APs in the largest class, and inspected classes in decreasing size until  […]

## 47. Research step 47 — finite-state carry certificates, explicit local-histogram APs, and a sparse-forbidden-window obstruction

[Comment 7227537359](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227537359) · 11694 UTF-16 code units · body checksum FNV-1a-32 `bef889fd` · direct curated source: no.

Sections: 1. Constructive finite-state certificate · 2. Explicit APs with all short linear window histograms equal, including matching boundaries · 3. A quantitative obstruction for local-window LP certificates · 4. Executed finite computational checks (Python)

- ¶4: For binary digits, read least significant first. An AP x+z=2y is equivalent to a path of carry states c_i in {-1,0,1}, c_0=c_n=0, satisfying x_i+z_i-2y_i=2c_{i+1}-c_i. The twelve possible labelled edges (c,x,y,z,c') are: (-1,0,0,1,0),(-1,0,1,1,-1),(-1,1,0,0,0),(-1,1,1,0,-1); (0,0,0,0,0),(0,0,1,0,-1),(0,1,0,1,1),(0,1,1,1,0); (1,0,0,1,1),(1,0,1,1,0),(1,1,0,0,1),(1,1,1,0,0). Thus  […]
- ¶6: A direct positive example: the language avoiding adjacent 00, with fixed Hamming weight, is AP-free. If a negative carry starts, the two endpoints must both have bit 0 at the start and complementary bits at the next position, so one endpoint has 00. Thus only nonnegative carries can occur; equal weights imply sum of internal carries zero by summing the carry equation. Hence all […]
- ¶8: For every L>=1 put r=L+1, D=2^r, p=D-1, m=rp, M=2^m-1=D^p-1. The binomial theorem gives p^2|M and D^j≡1+jp mod p^2. Define x=M/p^2, y=x+M/p, z=x+2M/p. These are distinct positive integers less than M, satisfying x+z=2y. Multiplication by D modulo M is cyclic rotation of the m-bit representation (by r bits), and D x≡y, D y≡z mod M. Thus all cyclic L-window histograms coincide. M […]
- ¶10: Consider the special automaton with states the (L-1)-bit suffixes (L>=2), transitions obtained by appending a bit if the resulting L-window is not in a forbidden set F. Let epsilon=|F|/2^L. Costs are arbitrary functions of the allowed L-window. For any anchor a and any LP certificate as in Section 1, the number of closed paths satisfies the universal bound \[ M_n\le 2^n\exp[-\l […]
- ¶12: Now suppose epsilon<1/(100L). The one-word suffix graph has a giant SCC containing at least 1-2(L-1)epsilon of its vertices. Indeed, for independent uniform (L-1)-words a,b, appending b to a gives a directed path with probability at least 1-(L-1)epsilon (each of its L-1 windows is uniform). Apply also to b->a. The probability that a,b belong to the same SCC is the sum of square […]
- ¶14: Independently choose a uniform (L-1)-bit anchor word a, and put the same word a at both ends of each of x_t,y_t,z_t (use the reading orientation consistently). For a good t this preserves the integer AP and the carry at each concatenation boundary is zero. A window crossing either of the two joins combines independent uniform anchor bits with a substring of a cyclic word, so it […]
- ¶16: For other anchors their SCC in the one-word graph contains at most s=2(L-1)epsilon<1/50 of all suffix vertices. Every closed path stays in that SCC. Each of the floor(n/(L-1)) disjoint (L-1)-blocks of its appended bits is one of those vertices. Thus M_n<=2^n s^floor(n/(L-1)), which implies the claimed bound (if no other SCC exists this case is empty). This completes the proof.
- ¶19: - Enumerated the twelve binary carry transitions exactly. Checked the short cyclic construction in Section 3 for L=2,...,8: r=4,4,6,6,8,8,10 respectively, p=15,15,63,63,255,255,1023. For all t in the chosen p/3 range checked integer AP identity; enumerated all t and cyclic window positions, checked the point-probability upper bound using Fraction. Maximum observed counts per pa […]

## 48. Research step 48 — exact connected-flow criterion and a universal obstruction for complete automata

[Comment 7227610426](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227610426) · 11557 UTF-16 code units · body checksum FNV-1a-32 `9eac2265` · direct curated source: no.

Sections: 1. Exact connected-flow criterion · 2. Universal theorem: complete strongly connected automata cannot pass · 3. Necessary state growth for arbitrary partial automata · 4. Actual computations in the current turn

- ¶2: Keep step 42 as best recorded analytical bound; no new asymptotic lower bound or change of exponent is claimed. This step replaces the sufficient local LP certificate by an exact decision problem for transition-histogram levels of arbitrary deterministic partial binary automata, and proves a nonlocal obstruction.
- ¶6: Exact decision algorithm: for a current finite edge set H, form the rational cone C(H) of nonnegative real flows with the conservation and the two histogram constraints. Its maximal support is U(H)={E: some flow in C(H) has m_E>0}. This is obtainable by finitely many rational LP feasibility tests, e.g. m_E>=1 by homogeneity. The cone contains a rational flow positive on all U(H […]
- ¶7: For an automaton passing the exact test, at every n>=1 with M_n>0 return words, choose the largest complete histogram class. It is AP-free and \[ r_3(2^n)\ge M_n/\binom{n+e-1}{e-1}\ge M_n/(n+1)^{2q-1} \] (for e>=1, otherwise no nonempty return words). The target exponent gamma<1/2 would follow from a family with q log(n+1)=O(n^gamma) and M_n>=2^n exp(-O(n^gamma)) for all suffic […]
- ¶8: The earlier step-47 Jensen LP infeasibility dual only requires a nonnegative circulation with positive carry mass and endpoint-sum histogram equal to twice the middle. Because the triple graph SCC is invariant under swapping endpoints, symmetrizing that circulation gives the two separate histogram equalities. However the support need not be connected to b, and simply adjoining  […]
- ¶12: For each carry c there are exactly four legal labelled binary triple edges; under uniform choice, each of x,y,z is independently of the current product state marginally a fair bit (not mutually independent). Thus the random walk on the closed irreducible product SCC choosing each outgoing labelled edge with probability 1/4 has a unique stationary probability distribution pi, po […]
- ¶13: A finite witness length bound follows from the directed Markov-chain tree theorem: if the product SCC has v<=3q^3 vertices and four labelled outgoing edges per vertex, the integer stationary tree weights t_i are positive and each <=4^(v-1) (each nonroot chooses one outgoing edge). Assign multiplicity t_i to every outgoing edge of vertex i. The resulting anchored Euler tour has  […]
- ¶15: For a q-state deterministic partial automaton with strongly connected transition graph that passes the exact test, at least one labelled edge is missing by Section 2. From any state some path of length at most q-1 reaches a state missing an edge (choose a shortest path), so some binary word of length <=q is not readable. Extend this unreadable word to length q. At most 2^q-1 of […]
- ¶17: Implemented the product graph, two-difference conservation matrix and maximal-support pruning in Python/scipy sparse matrices, using HiGHS to obtain candidate LP solutions. Initial exploratory sample (seed 20261128) of 300 randomly generated 3/4-state transition tables, restricted to strongly connected partial automata of numerical spectral radius >1.62, gave 27 distinct candid […]
- ¶18: Every one of these 264 classifications was then checked exactly: - for each of the 90 LP-feasible cases, solve the original f,h inequalities and reconstruct rationals with denominator <=100000, then check every row inequality using fractions.Fraction; - for each of the 174 collisions, find the surviving supported SCC, solve the histogram/conservation equations with every retain […]
- ¶19: Explicit example of the highest numerical growth rate in that sample: transition table by states 0,...,4 and bit columns 0,1 is ((0,1),(4,0),(4,3),(4,-1),(2,0)), where -1 means missing. Spectral radius approximately 1.9497875240786064. Product anchor SCC has 622 edges. Solve positive flow on all 622 edges, rational denominator 6, integer multiplicity total 6783, maximum multipl […]

## 49. Research step 49 — replace exact AP exclusion by a quantitative progression-density profile; independent CRT filters

[Comment 7227675229](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227675229) · 7723 UTF-16 code units · body checksum FNV-1a-32 `1a8f7c12` · direct curated source: no.

Sections: 1. Exact independent-prime filter and alteration · 2. Progression-density criterion for a qualitative improvement · 3. Continuous relaxation via soft filters · 4. Actual exact finite experiment

- ¶2: Do not resume optimizing the step-42 constant. No new asymptotic bound for r3 or priority claim in this step. The classical graph construction from progression-free sets to Ruzsa–Szemerédi graphs is not being assumed to reverse for arbitrary graphs. Instead consider an explicitly arithmetic random-projection construction, with nonzero permitted local AP counts.
- ¶5: Deleting one vertex per surviving AP, then averaging, proves the exact finite bound \[ r_3(N)\ge N\Delta-\sum_{d=1}^{\lfloor(N-1)/2\rfloor}(N-2d)\prod_i [\tau_i+(\delta_i-\tau_i)1_{p_i\mid d}]. \] In particular this allows local filters that are NOT AP-free.
- ¶6: All coefficients in the expansion of the product are nonnegative because 0<=tau_i<=delta_i. For any product P of a subset of the distinct primes, \[ \sum_{d\ge1:\ P\mid d}(N-2d)_+\le N^2/(4P) \] by comparison of the right-endpoint sum of the decreasing function (N-2Px)_+ with its integral on [0,infinity). Expanding and using this inequality gives the convenient bound \[ r_3(N)\ […]
- ¶8: For a single local set A write L=ln(1/δ), J=ln(δ/T). Since T>=δ/p, N=floor(exp J) is at most p. The filter theorem gives r3(N)>=3δN/4 at this scale. Thus a sequence of local sets with J→infinity and L=o(sqrt J) gives r3(N)>=N exp(-o(sqrt ln N)) along the resulting sequence. If J>=c L^(2+epsilon) with fixed positive c,epsilon, then the bound is N exp(-O((ln N)^(1/(2+epsilon))) a […]
- ¶9: Conversely, if a dense AP-free set in [M] is embedded into F_p for a prime 2M<p<4M (Bertrand applied at 2M), there are no additional modular APs since the integer discrepancy has absolute value <2M. Hence T=δ/p, J=ln p, and the density changes by a factor at most 4. Thus the proposed criterion is quantitatively equivalent along sequences, up to constants, to the exponent-improv […]
- ¶10: An important limit: independent CRT filtering itself does not amplify a bounded ratio J/L². For nontrivial factors with L_i>0, the log parameters of the convenient guarantee add, L=sum_i L_i and J=sum_i J_i. Thus if each J_i<=K L_i², then J<=K sum_i L_i²<=K L². Full-field factors have L=J=0 and do not affect the bound. Do not mistake concatenating many mediocre local filters fo […]
- ¶12: The same argument extends to f_i:F_{p_i}→[0,1]. Conditional on the independently chosen affine maps, independently for each integer n and each filter retain n with probability f_i(u_i n+v_i). Then δ_i=mean(f_i), τ_i=mean_{a,h≠0} f_i(a)f_i(a+h)f_i(a+2h), and a collapsed triple of DISTINCT integers survives with probability κ_i=mean(f_i³), not δ_i, because the Bernoulli draws at  […]
- ¶13: Threshold rounding loses only a linear term in the logarithmic profile: let A={a:f(a)>=δ/2}, so δ_A>=δ/2, T(A)<=8T(f)/δ³. Therefore \[ J(A)\ge J(f)-3L(f)-\ln16,\qquad L(A)\le L(f)+\ln2. \] Thus the continuous optimization of f with J≫L² (and J→infinity) would be enough; it would imply the same qualitative profile for hard sets. No claim that ordinary convex optimization solves  […]
- ¶15: Executed Python exhaustive enumeration of all nonempty subsets for primes 5,7,11,13. For each size retain a set minimizing the number of ordered nondegenerate APs, computed by modular integer membership. For fixed primes (5,7,11), enumerate all combinations of these per-size optima including full-field (inactive) choices. Since the exact finite bound is nonincreasing in every t […]
- ¶16: Explicit N=500 winner A_5={0,1,2} with delta=3/5,tau=1/10; A_7={0,1,3} with delta=3/7,tau=0; A_11={0,1,3,4} with delta=4/11,tau=0. The expected size is exactly 3600/77, expected surviving AP count 3456/385. Thus the certificate gives r3(500)>=ceil(14544/385)=38. Restricted optimum for strictly AP-free active local filters uses A_5={0,1} and the same other sets, expected size 24 […]

## 50. Research step 50 — dependent CRT filters and an entropy obstruction to binary type amplification

[Comment 7227749430](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227749430) · 8971 UTF-16 code units · body checksum FNV-1a-32 `88c29086` · direct curated source: no.

Sections: 1. General dependent-filter transfer · 2. Exact entropy rate for homogeneous binary type codes · 3. An explicit quadratic-profile obstruction for this type mechanism · 4. Executed finite exact search

- ¶2: Preserve step 42 as best recorded analytical estimate. No new lower bound for r3 or exponent improvement is claimed. The objective is to test a genuine enlargement of the independent-filter method of step 49, rather than tune its parameters.
- ¶4: Choose independent uniform nonzero slopes and uniform intercepts modulo p_i and retain integers n in [N] whose joint label lies in C. Each integer survives with probability Delta_C. For a fixed positive difference d, local AP labels have law P_i^diag if p_i divides d and P_i^nd otherwise, independently across i. Write E_S for the probability of the code event under diagonal law […]
- ¶7: Let K be the number of ones in one local AP. Exchangeability and convexity allow restriction to Q symmetric, where the marginal constraint becomes E_Q K=3u. Consequently the rate is the scalar convex dual \[ I(u)=\sup_{\lambda\in\mathbb R}\{3\lambda u-\log E_P e^{\lambda K}\}. \] For interior u this follows by exponential tilt, whose K mean increases continuously from 0 to 3 wh […]
- ¶11: Case 1/3<=u<=1: choose Q0=1-u,Q3=u,Q1=Q2=0. Omitting the nonpositive entropy terms gives I<=L0+J0+log(16/13). Binary entropy <=log 2 implies D>=u L0-log2>=L0/12 because L0>=log16. Since log(16/13)<log16/12<=D, I<=13D+144K0D². This proves the claimed uniform rate inequality.
- ¶12: Thus for the leading type-class log rates L=mD, J=m(I-D), one has J<=19L+144K0 L²/m. Combining rare-site binary upper types in this homogeneous fixed-law rate regime cannot generate a superquadratic profile from a bounded local quadratic profile. This is NOT a bound on arbitrary label codes, arbitrary alphabets, nonidentical or dense local filters, or finite parameter sequences […]
- ¶14: Then exhaustively enumerated every nonempty local set at each prime; grouped by (cardinality, ordered nondegenerate AP count), which fully determines the binary triple law (all one-role and two-role marginals are fixed by cardinality). Distinct laws counts: 5,9,23 respectively. Empty local sets are redundant because one can complement the constant label and relabel C. Tested al […]

## 51. Research step 51 — independent numerical reconstruction of step 42 and analytic dependency audit (no new bound)

[Comment 7227857927](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227857927) · 8997 UTF-16 code units · body checksum FNV-1a-32 `d108dff5` · direct curated source: yes.

Sections: 1. Independent geometric calculation by triangle area formulas · 2. First-level probabilistic certificate · 3. Second level with different primes and transform implementation · 4. Rigorous leading-constant decimal interval · 5. Review of the analytic dependencies and limitations · 6. Strategy and external comparison

- ¶2: After the second strategy review, stop generating equivalent criteria, small parameter scans or new C optimizations. This turn performs a fresh computation of the strongest recorded analytical candidate and reviews its transfer. No exponent improvement, no new asymptotic bound, no external peer review, and no Lean verification claimed. The computations below were actually execu […]

## 52. Research step 52 — effective normalized gluing and explicit all-large-N bound from the step-42 geometry

[Comment 7227972811](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7227972811) · 9687 UTF-16 code units · body checksum FNV-1a-32 `950004d6` · direct curated source: no.

Sections: 1. Uniform polynomial gluing · 2. Apply to the fixed step-42 hierarchy · 3. Explicit negative determinant moment · 4. Effective shell transfer · 5. Actual exploratory calculations and limitations

- ¶2: No new leading constant or exponent improvement. After step 51, make the strongest recorded analytic construction effective, rather than produce another equivalent sufficient criterion. The following is a mathematical derivation using the geometry and certified lower volume of steps 29, 39, 42 and 51, not a fresh independent volume computation or Lean proof.
- ¶6: With d_h horizontal coordinates and weights <=1, the resulting normalized gap controls the vertical squared torus distance and horizontal squared distances with all inherited weights multiplied by w_y. The common horizontal map is twice the old map (to cover direct and doubled branches, sign harmless). A valid coefficient is \[ c_{\rm new}=\min(c_h/224,1/[28(d_h+1)]). \] Indeed […]
- ¶11: For x=ln N>=10^9 choose k nearest to k0=sqrt(2x/(D L))>=1 (D*35001=1820087001<2*10^9). Then k>=k0/2 and k<=2k0. Since L>1, exp(-2x/(Dk))<=exp(-k/4); k exp(-k/4)<=4, cD/36<1/4, so the second argument of the min is <=sqrt k. Exact optimization identity \[ Lk+2x/(Dk)=C42\sqrt{x}+L(k-k0)^2/k\le C42\sqrt{x}+35001/4. \] Also sqrt(k)>= (2/(D*35001))^(1/4) x^(1/4)/sqrt2. The remaining  […]
- ¶13: The main result is the explicit normalized potential recursion and finite transfer; it inherits the step-42 geometric exclusions and numerical volume certificate (reproduced in step 51, not recomputed this turn). No new leading constant, exponent improvement, Lean verification, independent peer review or novelty claim. Keep issue open and verified checkpoint unchanged.

## 53. Research step 53 — mixed-dimensional tensorization and local determinant estimates: explicit stronger lower bound

[Comment 7228063763](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228063763) · 8979 UTF-16 code units · body checksum FNV-1a-32 `ac65b8cc` · direct curated source: yes.

Sections: 1. Use the actual certified submeasures in the hierarchy · 2. Local expectation bounds rather than a tiny global negative moment · 3. Mixed product shell transfer · 4. Dimension interpolation without changing the leading constant · 5. Actual computation this turn

- ¶2: This is a direct improvement of the explicit effective lower bound of step 52, NOT of the leading constant or exponent. The result inherits the step-42 geometry and certified volume lower bounds, and the normalized curvature gluing of step 52. No new priority claim, Lean verification or independent review.
- ¶8: Elementary lemma: if the vertical marginal density is <=M and there are R disjoint regimes, each of the left/right distances d_s to the regime endpoint satisfies Pr(d_s<t)<=min(1,RMt). Integration of the tail Pr(-ln d_s>u) gives E[-ln d_s]<=ln(RM)+1 when RM>=1. Thus the root contribution to E Z is at most 2h(ln(RM)+1).
- ¶9: For a 3D seed with normalized Haar, volume >1/7, and fewer than 1000 regimes (verified counts of vertical pieces are 307,302,296,296,292 for the five seeds), the vertical marginal density is <=7. Its root contribution is <40 (h=2, ln7000<9). For any inner planar seed with at most 3 vertical regimes, the UNNORMALIZED Haar integral of its Z is at most \[ 2\sum_I |I|(1-\ln|I|)\le2 […]
- ¶10: For the 52D normalized submeasure the vertical marginal is bounded by R1=max_i(V_i/V_*)^17/W1<2, where V_i are the full 3D seed volumes of step 39. The inequality was checked in this turn by exact Fraction recomputation from the step-51 radial polynomials. There are at most 10 outer regimes. Thus its root contribution is <=51*2(ln20+1)<408. For its children, drop the radial res […]
- ¶13: Take k copies of the 52001D block and j copies of the 52D block, with k,j>=0 and m=k+j>=1. The total dimension is d=kD+52j, certified product mass V=V2^k V1^j, and common valid curvature c as in step 52 (the smaller block has a larger coefficient). Under the normalized product of the submeasures, E Z_total<=120d. By Markov at least half the mass has Z_total<=240d, i.e. determin […]
- ¶14: For a torus AP in S, curvature and the common shell imply a weighted squared endpoint-distance bound <=2w/c. Conditional on its midpoint, allowed Haar step measure is at most \[ \left(\frac{4\pi e w}{cd}\right)^{d/2}e^{240d}. \] Use ellipsoid volume and the Haar-preserving surjective integer map of the weighted distance, including multiplication of the step by 2. Set \[ w=\min\ […]
- ¶16: The identity D=1000*52+1 and L2=1000L1-ln W2 gives \[ L1-52a=(L1+52\ln W2)/D\le L1/D<35/D. \] Thus for j<=1000 the density overhead above a*d is <1. The previously verified bounds V_*>1/7>e^-2, W1,W2>1/2>e^-1 give L1<35, L2<35001 and a<1. Also V_*<1/6<e^-1 gives a>17000/D>1/5.
- ¶17: Let x=ln N>=1400 and d_*=sqrt(2x/a)>52. Choose k=floor(d_*/D), and j the nearest nonnegative integer to (d_*-kD)/52. Then 0<=j<=1000, d>=52, |d-d_*|<=26 and d_*/2<=d<=1.5d_*. The exact identity \[ ad+2x/d=C42\sqrt x+a(d-d_*)^2/d \] shows rounding loss <=676/52=13. Together with the density overhead, total loss <14. Also 2x/d=a d_*²/d>= (4/9)a d>d/12, so d exp(-2x/d)<=12. Conseq […]
- ¶19: Used the existing exact rational radial-area polynomials from the independently reconstructed step-51 Python state. Recomputed the five exact seed volumes via the piecewise affine outer profile substitutions, with vertical polynomial counts [307,302,296,296,292] and decimals [0.16505527082507826,0.16541817083500832,0.16555144716945028,0.16560141996122904,0.16561625162620522]. E […]

## 54. Structural branch S1 (after step 53) — residue-class surgery and exact extension witnesses

[Comment 7228508856](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228508856) · 7867 UTF-16 code units · body checksum FNV-1a-32 `0627f68a` · direct curated source: no.

Sections: 1. Exact residue-class replacement · 2. Many individual extension points for classical dense sphere layers · 3. Actual finite experiments (Python, executed)

- ¶2: Freeze step 53 and the previously recorded analytical candidate. This starts the structural branch requested by the user, not a new asymptotic lower bound. No optimization of the leading constant/prefactor, no Lean verification, independent review or priority claim. The following proofs and finite checks were carried out in the current turn.
- ¶4: For x∉A define g_A(x) as gcd of the positive steps of all APs containing x and two points of A (gcd of empty family =0). Such a blocking AP containing x in X_c has all three vertices in X_c iff q divides its step; by oddness, either both its other vertices are in X_c or neither. Hence U_c=A_c ∪ {x∈X_c\A : q divides g_A(x)}. For X an interval of N integers and a slice containing […]
- ¶6: There exists r for which |A_r|≥(7/16)b^d/(4b² sqrt(d)+1) and at least b^d/8 individually unblocked points of this kind. Proof: under uniform box measure E is sum of iid squared digits, variance ≤d b^4/4. Chebyshev places ≥15/16 of mass within ±2 b² sqrt(d) of the mean. Choose m the least integer median of E (cdf≥1/2). Every atom has probability ≤1/b by conditioning on the first […]
- ¶7: Further direct extension: if r<(d-1)(b-1)², take the line with the first d-1 digits all b-1, and the last digit of the parity opposite to r minus the fixed squared norm. Its b/2 points are all unblocked and lie in one residue class mod B^(d-1) (odd), disjoint from A_r. Any AP-free choice of last digits can be added simultaneously by the exact surgery. In particular the full she […]
- ¶9: Separate surgery experiment with odd base 7,b=4,d=4, energy 14, 24 original points: A=[66,72,108,120,156,162,360,366,444,462,492,504,696,708,738,756,834,840,1038,1044,1080,1092,1128,1134]. Fix residue 0 mod 7. Remove its six points [462,504,756,840,1092,1134] temporarily. Exactly 61 of 64 box points in that class are allowed; their induced AP hypergraph contains 203 edges. SciP […]

## 55. Structural branch S2 — exact simultaneous sphere extension by parity, including a constant fraction of any competing construction

[Comment 7228670506](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228670506) · 5410 UTF-16 code units · body checksum FNV-1a-32 `48226780` · direct curated source: yes.

Sections: 1. Simultaneous extension lemma · 2. A direct constructive simultaneous extension · 3. A stronger structural statement relative to a competing AP-free set · 4. Executed finite check in the current turn

- ¶2: Freeze step 53. This is a solution of the mixed-AP compatibility subproblem posed in S1, not an improvement of the square-root exponent or a claim about the best geometric construction. Work in the ordinary grid X={0,...,b-1}^d, encoded using base 2b-1, so all integer APs are digitwise (as proved in S1).
- ¶7: For the unshifted E=||v||², let A_r be the full shell and A_r^int its points with v_1<=b-2. The translation B=A_r^int+e_1 is AP-free and its norm is r+2v_1+1>r, with opposite parity. Thus the entire full shell can be retained while adding at least ceil(|A_r^int|/2) new points. If r<d(b-1)^2, symmetry of the full shell and the bound on the number of upper-boundary coordinates of […]
- ¶12: Python enumerated the subbox with v_1<=b-2 and chose its largest shell (ties by smallest r); reconstructed the full shell in X, translated the interior points by e_1, and retained the larger sum-mod4 class. Encoded using base 2b-1 and checked all increasing endpoint/midpoint pairs by exact integer membership. Results (b,d,r,full shell,interior points,added points,total): (8,4,5 […]

## 56. Structural branch S3 — simultaneous extension by all isolated vertices of a thick layer (unbounded extension factor)

[Comment 7228782453](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228782453) · 5138 UTF-16 code units · body checksum FNV-1a-32 `4b220bfd` · direct curated source: yes.

Sections: Theorem · 1. Isolated vertices of every band · 2. Most of the box is good when W is a small positive multiple of d · 3. Select a dense band and a full sphere · 4. Uniform bound on sphere size and unbounded relative gain · 5. Relation to existing lower bounds and remaining objective

- ¶2: Freeze step 53. This resolves a scaling question left by S2 for the classical carry-free box, not the qualitative Erdős 142 exponent target. Pure mathematical derivation in this turn; no finite numerical search or computational certification claimed. The thick-annulus mechanism is related to the known Elkin / Green–Wolf constructions; the specific claim here is simultaneous ret […]

## 57. Structural branch S4 — exact compatibility of full central spheres and a ceiling on isolated-vertex extension

[Comment 7228812604](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228812604) · 5731 UTF-16 code units · body checksum FNV-1a-32 `3c438653` · direct curated source: yes.

Sections: 1. Complete central shells: exactly consecutive squared energies may coexist · 2. Uniform upper bound on all isolated vertices, independently of the width of a band · 3. Decision

- ¶2: Freeze step 53. This is a negative result for the specific exponential extension target posed after S3, with an exact positive characterization of compatible full layers. No improvement of r3, no computational experiment, no Lean verification, no independent review or priority claim. The proofs below are direct mathematical arguments, not extrapolations from finite data.
- ¶5: Proof of the obstruction: write Delta=s-r>=2. Set a=floor((b-1)/2)>=b/4. If Delta is even, write Delta=2k. If odd, Delta>=3, first reserve a 3-coordinate block y=(1,1,2), h=(1,1,-1); its norms are E(y)=6 and E(h)=3, with dot product zero and y±h in X. Write remaining Delta-3=2k. In both cases write k=t a²+u, 0<=u<a². Lagrange's four-square theorem represents u as sum of four sq […]
- ¶11: The exceptional fraction of the box is <=2^d (2K/b)^(d/2) by a union bound over subsets of boundary coordinates (for b>=2K; independence under uniform box measure). It is o(b^-2), uniformly in the assumed range of b, by taking logs and using ln b>=kappa_0 d. Each integer norm shell has size O(b^{d-2}) uniformly by the eight-square formula argument in S3: fix d-8 coordinates and […]

---

Mechanical scan totals: 57 comments; 414713 UTF-16 code units; 708 nonempty text blocks outside code fences; 219 subordinate headings; 284 candidate excerpts. No mathematical correctness, completeness of extraction, or novelty claim.
