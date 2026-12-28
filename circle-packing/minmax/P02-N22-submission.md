# P02, n = 22: computer-assisted optimality proof candidate for the classical Reis packing

**Claim.** I submit a computer-assisted proof candidate that the classical configuration of 22 equal disks in a disk is globally optimal. The packing configuration is credited to George E. Reis (1975) by [Packomania](https://packomania.com/cci/cci.html). The contribution claimed is a global optimality certificate, not discovery of the configuration or the site's numerical record (currently held by joegun). I welcome independent mathematical and computational review.

### Normalization and exact value

Let $R_{22}$ be the minimum enclosing radius of 22 disjoint-interior unit disks. The P02 optimum is $r_{22}=1/R_{22}$. The proposed exact value of $R_{22}$ is the unique root $R_*$ of the explicitly defined scalar contact-framework equation $F(\mathbf 2,R)=0$ (defined below), isolated in the 50-digit interval $(L,U)$. The exact root, not a rounded numerical value, is the claimed optimum.

A separate rational upper witness and conditional global lower certificate give the interval

```text
L = 5.43971895907221345548572088220456245009053985410225
U = 5.43971895907221345548572088220456245009053985410226
L < R_22 <= U
```

The bracket has width $10^{-50}$. Taking reciprocals and rounding outward gives the following P02 radius interval:

```text
0.18383302658168167726441148051320728071482317422704690
<= r_22 <
0.18383302658168167726441148051320728071482317422704725
```

The rational upper witness is independently checkable without any global-search assumption. The lower bound and exact identification depend on coverage and the reductions below.

### 1. Boundary projection and transfer

Write $B=R-1$ and $Q=B-4/B$. Centers satisfy $\|P\|\le B$ and pair distances at least 2. For a center of radius $r\ge Q$ and another center of radius $s\le B$, radial projection of the former to $B$ changes squared separation by $(B-r)(B+r-2s\cos\theta)\ge0$ by the original separation inequality. Project each eligible center. Remaining inner radii are at most $Q$. Assign the origin an arbitrary angular label and resolve tied angles in any consistent cyclic order.

Use rational test radius $R_0=5.4397189591$, with $B_0=R_0-1$ and $Q_0=B_0-4/B_0$. Fourteen outer centers are impossible, since $28/B_0>44/7>2\pi$ and every cyclic boundary spacing is at least $\alpha=2\arcsin(1/B_0)$. By [Oler's finite packing inequality](https://doi.org/10.4153/CMB-1961-018-7) applied to the inner centers scaled by $1/2$, their count is at most $\pi Q_0^2/(2\sqrt3)+\pi Q_0/2+1<18$ (use $\pi<22/7$ and $\sqrt3>1.732$). Thus $5\le m\le13$ boundary centers suffice; the exhaustive triple-graph pass also includes $m=4$.

For any hypothetical smaller feasible radius, first enlarge its container if necessary to $R\in[5.4397189590,R_*)$ and project at that actual radius. Transfer it to $R_0$ by preserving all angular coordinates and normalized inner radii $x_i=r_i/Q(B)$, scaling the inner layer by $Q_0/Q(B)$ and boundary layer by $B_0/B$. Inner-inner and wall-wall distances do not decrease. Outer-inner non-overlap is preserved because the cosine cutoff for positive $x$ is $1/(2x)+xQ(B)/(2B)$, increasing with $B$; the origin is handled directly. This is a one-way feasibility implication, not a contraction of arbitrary feasible test-radius configurations.

### 2. Global search at the rational test radius

Conservative angle and radial bounds are generated from rational Taylor/Machin inequalities. Let $h_i$ be the lower angular clearance between an inner center and a boundary center, $d_{ij}$ a lower inner-inner angle, and $\alpha$ a boundary-boundary angle lower bound. The directed arc from inner $i$ to $j$ must be at least $d_{ij}$ and, when it contains $C_{ij}>0$ boundary centers, at least $h_i+h_j+(C_{ij}-1)\alpha$. Integer difference-constraint closure on angles and counts gives necessary conditions; a contradictory cycle excludes the entire radial interval. Bisection covers the parent including its split point. No numerical optimization decides an exclusion. Four-corner angle bounds follow from separate convexity of squared distance at a fixed angle. The exact radial moment bound $\sum_{i=1}^j r_i^2\ge j(j-1)/2$ follows by comparing the moment of $j$ disjoint unit disks with the centered disk of equal area. The [detailed audit](https://github.com/555tery/quandle-orbit-series/blob/a95d297dba53d236cefe56af5c9b5f6502771d53/circle-packing/minmax/N22-council-review-2026-12-28.md) spells out the three-graph invariants and soundness of the pruning.

Two complementary archived C++ searches are used, not independent duplicate proofs:

- Triple graph (grid 256): all eight profiles $m=4,\ldots,11$ excluded from their roots, 24,035,128 total visited nodes, zero terminal, pending or deferred boxes. Its $m=12,13$ checkpoints are incomplete and are NOT used as exclusions.
- Fixed composition: enumerate all weak compositions of $m$ into $22-m$ cyclic inner gaps modulo the dihedral action. For $m=12$, all 14,938 classes are excluded (14,919 by base grid, 16 additional by grid 512, 3 by 1024). For $m=13$, 11,405 of 11,410 classes are excluded by the base grid, three more by 512, and class 11344 by its complete sparse refinement through grid 8192. Class 11405 is the only residual class. The fixed-composition kernel uses conservative small-order lower bounds through 10 in these profiles (the source table extends to 14; see manuscript Appendix E). These are necessary bounds, not presumed upper optima.
- The residual gap word is $(1,1,1,2,2,1,1,2,2)$, and its cover is refined from the initial grid 2048 through successive doublings to $2^{23}$. There are 1,072,189 surviving radial boxes and no pending boxes. These boxes are a necessary cover, NOT realizable packings or exclusions at $R_0$. A reflection sends the second branch's coordinate hull into the first (536,095 and 536,094 boxes), not a bijection of the saved leaves.

**Origin-collapse rule.** The fixed kernel can move an inner center to the origin at $R_0$ when every other inner radius is at least 2, retaining its angular label and gap word. If a feasible lifted witness underwent this operation, later sound narrowing, splitting and grid scaling would preserve a feasible zero-radius witness in some final leaf. But all lower endpoints of all 1,072,189 final leaves are strictly positive (checked exactly; minimum 1,198,313). Thus no feasible surviving path could have applied collapse. The original witness's normalized radii therefore survive intact, up to dihedral relabeling. No collapse at $R_0$ needs to be transferred back to $R$.

### 3. Separate rational bracket

The public archive contains a rational witness at $U$: 22 rational centers checked by all 22 containment inequalities and 231 pairwise squared-distance inequalities. The lower certificate at $L$ computes a contradiction in the reflected hulls, rescaled using $Q(L-1)$. Ten necessary scalar angle-cycle inequalities are linearized over the whole hull with exact interval derivative bounds. Exact rational inversion of the first nine rows gives nonnegative dual contractions and a positive null vector $w$ with $w^TA=0$. At the final iteration $w^Tb<0$ (approximately $-3.6488\cdot10^{-51}$, exact Fraction comparison), contradicting all ten affine necessary inequalities. This lower certificate depends on the earlier global cover; its output alone does not establish global coverage.

### 4. Exact contact framework and local exclusion

The 13 boundary centers are $Y_0,\ldots,Y_{12}$ indexed cyclically; the nine inner centers are $X_0,\ldots,X_8$. In the normalized framework rotate $Y_7$ to $(-B,0)$. Introduce 30 distances $p_j$: 12 successive boundary chain chords along $Y_1,\ldots,Y_{12},Y_0$ (the gap $Y_0Y_1$ is not a chain contact), and 18 distances used in nine successive oriented circle intersections, as follows:

- reconstruct $X_6$ from $Y_0,Y_1$;
- reconstruct $X_7$ from $X_6,Y_2$; $X_8$ from $X_7,Y_3$; $X_0$ from $X_8,Y_5$;
- reconstruct $X_2$ from $X_0,Y_7$; $X_3$ from $X_2,Y_9$; $X_4$ from $X_3,Y_{11}$;
- reconstruct $X_5$ from $X_4,X_6$; $X_1$ from $X_0,X_2$.

Every circle intersection uses the positive orientation branch fixed by the localized configuration. For a wall chord $p$ the rotation is $(1-p^2/(2B^2), (p/B)\sqrt{1-p^2/(4B^2)})$. For circles of radii $u,v$ with centers $A,C$ and $D=C-A$, write $t=(u^2-v^2+\|D\|^2)/(2\|D\|^2)$; the positive intersection is $A+tD+\sqrt{u^2/\|D\|^2-t^2}\,JD$, where $J$ is the counterclockwise quarter-turn. This specifies all coordinates algebraically with square roots. Define the remaining squared-distance residual

$$
F(p,R)=\|X_1-X_5\|^2-4 .
$$

At a feasible packing all 30 distances satisfy $p_j\ge2$ and $F\ge0$.

The global hull localizes the arrangement. At the test radius, write the twelve chain gaps as $\alpha_0+e_j$ with $\alpha_0=2\arcsin(1/B_0)$ and $e_j\ge0$. The two half-gaps at $X_6$ have clearance $\ge h_6$, so $\sum e_j\le\Delta=2\pi-12\alpha_0-2h_6\le95\cdot10^{-8}$. With $Y_7$ at angle $\pi$, the two chain halves have six gaps each; if their excess sums are $E_l,E_r$, the angular position of $X_6$ relative to the positive axis lies between $-\Delta/2+E_r$ and $\Delta/2-E_l$. Each boundary deviation is $\le\Delta$. Max-plus closure bounds each other inner angle relative to $X_6$; using a $95\cdot10^{-8}$ allowance gives the stated Cartesian enclosure after anchoring $Y_7$. For the original-radius witness the same angles hold but inner radial intervals are rescaled by the true $Q(B)$. The strengthened [256-bit council verifier](https://github.com/555tery/quandle-orbit-series/blob/328e697da368475210e5e6d839e739f5db8711ac/circle-packing/certificates/n22/verify_n22_algebraic_council.py) explicitly uses $[Q_{\min}l_i/2^{23},Q_0u_i/2^{23}]$, where $Q_{\min}=Q(4.4397189590)$, rather than just $Q_0$. This ensures the same bounds cover every original radius in the local interval. The verified wall displacement allowance is $B_0(95\cdot10^{-8})+10^{-10}$; the independent contact distances are within $[2,2.000005]$ (outer chord parameters) or $[2,2.00007]$ (inner contact parameters). In particular the outer chord upper bound follows from the lifted chord at $B_0$, which is no smaller than its original-radius counterpart.

Exact interval differentiation of the implicit intersection equations certifies on this parameter cube and $R\in[5.4397189590,5.4397189591]$ that

$$
\frac{\partial F}{\partial p_j}<-1\quad(1\le j\le30),
\qquad 64<\frac{\partial F}{\partial R}<72.
$$

All nine intersection determinants are strictly positive; the localized original coordinates are in the chosen IFT boxes. Along straight parameter homotopies from $(\mathbf2,R_0)$ a first exit is impossible: the displacement is $<0.0019$ and the initial coordinate error $<10^{-8}$, strictly inside radius $0.002$. A limit point before a proposed exit remains in the interior and the implicit function theorem extends the branch. Positive determinants force the unique positive oriented intersections, allowing no branch switch. This establishes the uniform continuation, not merely signs at a numerical solution.

The verifier checks strict signs $F(\mathbf2,L)<0<F(\mathbf2,U)$ using 256-bit outward interval arithmetic. Hence the 50-digit interval directly isolates the unique scalar root $R_*$ even independently of the separate cycle certificate. At this root there are 31 exact inter-disk contacts and 13 boundary contacts, all 200 other squared pair distances exceed 4.395, and every inner center satisfies containment. Thus the exact root is attained.

If a feasible packing existed at $R<R_*$, the projected and localized framework gives $p\ge\mathbf2$ and $F(p,R)\ge0$. However the derivative certificates imply $F(p,R)\le F(\mathbf2,R)<F(\mathbf2,R_*)=0$. Contradiction. Along with the global cover this identifies the exact optimum; the separate rational bracket is not the definition of equality.

### Reproduction and review

- [Supplemental manuscript](https://github.com/555tery/quandle-orbit-series/blob/c7ab7390c240902eaa965d2e331dbdb4ca3c7790/circle-packing/Disks-21-22-23-revised.pdf). Its §7.2/§7.4 uses an alternate wall-only lift for the local argument; here both routes use the normalized lift and widened original-radius intervals.
- [Original certificate archive, 23,523,368 bytes](https://github.com/user-attachments/files/35840056/n22_full_research.zip)
- [Original public discussion](https://github.com/555tery/quandle-orbit-series/issues/113) ([fixed-cover result](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7393379517), [algebraic result](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7393933493)); [public attachment provenance](https://github.com/lefttosolve2/open-math-agents/pull/185910#issuecomment-7394574573).
- [Fresh full replay guide with exact commands and pinned checkers](https://github.com/555tery/quandle-orbit-series/blob/300615ecc7a102e7e2d5752f7d025c85c10da50a/circle-packing/minmax/N22-replay.md) (use this, not the manuscript-internal file paths).

Archive SHA-256:
```text
b7a2d4815ecad1ce65607cf11c91caff91222b41eeb3991a4520f89c67a48adc
```
The pinned replay guide runs every global stage from the roots (not the archived progress files), validates the exact tables and compares all output arrays and leaf hashes. The final leaves SHA-256 is 28e2d7b4bd959c05e66fa8e65df8154003e23054f3c60bb052e02625b7b402e6. Saved arrays are not standalone proof traces.

### Review scope

Brandon Hilde [reported reproducing the rational bracket and the local certificate](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7399088809) and [a separate search](https://github.com/BrandonHilde/arc-chord-bench/tree/main/optimality-22) that left only class 11405. His independent search used protected floating-point refinement tables above its grid 300 with exact spot checks, and did not independently audit the original triple-graph kernel or the full algebraic continuation. His larger hull from his separate search also passed the unchanged rational lower certificate. This corroborates the interval, not an independent proof of exact global equality.

**Fresh same-source replay (28 December 2026).** ZIP and manifest integrity, exact tables, all local checks, all eight triple-graph profiles (24,035,128 nodes), all 26,348 base fixed-composition classes and finer retries, and every sparse cover stage passed. All archived outputs matched, including the byte-identical 1,072,189 final leaves. [Dated audit](https://github.com/555tery/quandle-orbit-series/blob/e01695afe1041240a99859b1ac4384becaf34bc4/circle-packing/minmax/N22-review-2026-12-28.md). Same-source replay is not a clean-room proof.

**Independent AI-assisted council audit.** Six reviewers examined the geometry, both global kernels, root/IFT certificate, rational bracket and submission. The center-collapse implication and original-radius enclosures were explicitly checked; independent interval implementations corroborated the strict signs at L and U. The revised verifier passed. The [council report](https://github.com/555tery/quandle-orbit-series/blob/a95d297dba53d236cefe56af5c9b5f6502771d53/circle-packing/minmax/N22-council-review-2026-12-28.md) records exact scope and limitations. No blocking error was identified, but this is not independent referee acceptance.

This work is AI-assisted; I do not claim a formally verified theorem, peer-reviewed acceptance, or ownership of the numerical packing record. I request recognition only if MinMax Arena's own mathematical and computational review verifies the proof.

Danil Pokulevskii (GitHub: 555tery)
