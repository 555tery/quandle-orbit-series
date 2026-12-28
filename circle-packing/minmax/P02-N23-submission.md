# P02, n = 23: computer-assisted optimality proof candidate for the classical Reis packing

**Claim.** I submit for independent review a computer-assisted proof candidate for the global optimum of 23 equal disks in a disk. The known configuration is credited to George E. Reis (1975) by [Packomania](https://packomania.com/cci/cci.html). The original numerical seed in my certificate is the MinMax layout (Sigmoid with Codex); the current site record is held by joegun, building on Joost de Winter. I claim a proof of its optimality, not the discovery of the layout or the numerical leaderboard record.

### Normalization and exact proposed optimum

Let $R_{23}$ be the minimum radius of a disk containing 23 nonoverlapping unit disks. The P02 common radius is $r_{23}=1/R_{23}$. The exact candidate $R_*$ is defined by the isolated root of a 45-variable quadratic system (below). The rational root bracket, of width $2\cdot10^{-90}$, is

```text
5.54520422257485826852338368759715420092797290484433574686697177377767483658263356280715232338154
< R* <
5.54520422257485826852338368759715420092797290484433574686697177377767483658263356280715232538154
```

Taking reciprocals and rounding outward, the corresponding unit-container radius is within

```text
0.1803360092544365003492521932518838053584277589379404765079559806982428351539270274922024662011
< 1/R* <
0.1803360092544365003492521932518838053584277589379404765079559806982428351539270274922024662663
```

The exact root, not those rounded numbers, is the claimed optimum. The current rational MinMax record lies within this interval.

### 1. Exact attainment

Put $b=R-1$ and let $P_0=(b,0)$ be a distinguished boundary center. The variables are the Cartesian coordinates of $P_1,\ldots,P_{22}$, plus $b$. Define $g$ by the following 33 pair residuals $\|P_i-P_j\|^2-4$:

```text
(1,0) (2,0) (3,1) (4,0) (5,1) (5,3) (6,2) (7,3)
(8,4) (8,6) (9,5) (9,7) (10,4) (10,5) (11,6)
(12,7) (13,8) (14,9) (15,10) (15,14) (16,11)
(16,13) (17,12) (17,14) (18,13) (18,15) (19,15)
(20,16) (20,18) (21,17) (21,19) (22,18) (22,19)
```

The other 12 residuals are $b^2-\|P_i\|^2$ with $i=1,2,3,6,7,11,12,16,17,20,21,22$. All 45 residuals are nonnegative for any feasible anchored packing; contact equalities are required only for the exact candidate.

The archive's rational local23_data.json gives the nominal vector and proposed inverse Jacobian $M$, with closed sup-norm root ball radius $10^{-90}$. Exact rational bounds show that $x\mapsto x-Mg(x)$ maps this ball into itself and contracts it (Lipschitz upper bound approximately $1.055\cdot10^{-88}$; nominal residual $<4.814\cdot10^{-96}$). The verified approximate-inverse norm condition implies $M$ is invertible. Therefore its fixed point is a zero of $g$, and the root is unique within this ball. The verifier checks every remaining inequality strictly: 220 inactive pair constraints (minimum squared-distance gap $>0.451$), 10 inactive wall constraints (minimum squared gap $>10.068$). There are 33 inter-disk contacts and 13 wall contacts at the root. Thus $R_{23}\le R_*$. No uniqueness of the global optimal configuration is claimed.

### 2. Normalization of a hypothetical better packing and geometry

Assume $R_{23}<R_*$. Enlarge a feasible smaller packing to some $R_1\in(\max(R_{23},R_*-10^{-10}),R_*)$ and write $b_1=R_1-1$. For $b>2$, set $q(b)=b-4/b$. If a center with radius $r\ge q(b)$ is moved radially to $b$, its squared distance to a center of radius $s\le b$ changes by $(b-r)(b+r-2s\cos\theta)$, which is nonnegative by the original pair separation: $b+r-2s\cos\theta\ge b+(4-s^2)/r\ge0$. Sequentially project all eligible centers. Remaining core radii are at most $q(b_1)$.

Take exact test radius $R_0=5.5452042226$, $B=R_0-1$. Lift only the boundary centers to radius $B$ (the core radii and all angles remain unchanged). Boundary-boundary distances increase with radius; each lifted wall point's distance to a core point of radius $\le b_1$ does not decrease. Since $q$ is increasing, the core fits the test-radius normal form. The original wall radius lies in $[B-10^{-9},B]$, by the root bracket and choice of $R_1$. Use this original radius interval in the final coordinate certificate. This is a one-way implication for the hypothetical packing, not a claim that arbitrary test-radius packings may be shrunk.

At $B$, [Oler's finite packing inequality](https://doi.org/10.4153/CMB-1961-018-7) applied to the core scaled by $1/2$ gives at most $1+\pi q(B)^2/(2\sqrt3)+\pi q(B)/2<19$ core centers. The wall angle condition $15\alpha>2\pi$ where $\alpha=2\arcsin(1/B)$ rules out 15 or more wall centers. The original rational table verifier certifies both numerical inequalities, so the ten profiles $m=5,\ldots,14$ of boundary count cover all possibilities. Rotate and relabel the core to put a minimum-radius center first; reflection permits $r_1\le r_{k-1}$. Choose any consistent cyclic order for tied angles and an arbitrary angular label for the origin, when present. The actual root/refinement replay uses neither optional ring restrictions nor center deferral; no core center is moved during this search.

### 3. Certified global search

Let $\theta_i$ be the increasing unwrapped core angles, $p_i$ prefix wall counts, $k=23-m$; for an arc $i\to j$ use wrap indicator $w=[j<i]$ and intervening wall count $c=p_j-p_i+wm$. Write $D(r,s)$ for the necessary pair-angle lower bound by cosine law; let $h(r)=D(r,B)$. Every feasible arrangement obeys

$$
\theta_j-\theta_i+w2\pi\ge D(r_i,r_j),
\qquad
2h(r_i)+(m-1)\alpha\le2\pi;
$$

when $c>0$, the same directed arc is at least $h(r_i)+h(r_j)+(c-1)\alpha$. Conservative integer-scaled Taylor cosine bounds and rational Machin bounds on $\pi$ certify all lower angles and an upper total turn. The wall clearance $h$ is nondecreasing on $[0,q]$. The four-corner lower bound for $D$ holds over a rectangular radial interval: squared distance is separately convex in each radius at fixed angle, so its maximum is at one corner. Radial pruning also uses the triangle inequality, sorted-radius lower bounds from established smaller packings (through 14), and a moment inequality $\sum_{i\in J}r_i^2\ge|J|(|J|-1)/2$ by comparing the polar moment of the union of unit disks with the centered disk of equal area.

The C++ search uses three graphs of necessary difference constraints: $W_{ij}\le\theta_j-\theta_i$ (angles), $C_{ij}\ge p_j-p_i$ (counts), and $T_{ij}\le(\theta_j-ap_j)-(\theta_i-ap_i)$, where $a$ is a lower wall angle in integer-scaled angle units. The feedback rules include strengthening $T_{ij}$ by $W_{ij}-aC_{ij}$, bounding $C_{ij}$ by $\lfloor(-W_{ji}-T_{ij})/a\rfloor$, and strengthening $W_{ij}$ by $T_{ij}-aC_{ji}$. Closure of each graph combines necessary inequalities; a contradictory diagonal excludes a box. Certified lower angle bounds over each discarded interval justify radial shaving. Radial splits share their midpoint, and integer count splits partition adjacent integer values. Cached contradictory cycles are re-evaluated on the current box, not treated as universal contradictions. Floating-point ranking may choose the next split, not decide an exclusion. Exact C++ arithmetic supplies the pruning decisions.

The original archived global chain reports:
- all ten root searches at grid 128, 86,816,717 visits;
- all 326 continuation/refinement batches, 36,684,727 visits;
- complete closure of profiles $m=5,\ldots,12,14$ after their continuations, including the full terminal covers of 12 and 14;
- all descendants of the $m=13$ root covered by a 324-file provenance DAG: 183 nonempty terminal batches, 2,467,169 surviving necessary-condition boxes on grid 512, in ten ordered count words.

These boxes are a necessary cover, not feasible packings. No pending branch is counted as excluded. The root/provenance and grouping verifiers check exact hashes, child ranges, counts, closed split coverage and source-array correspondence. When increasing the grid, radial integer endpoints are multiplied by the grid ratio and count matrices are retained.

### 4. Exact affine exclusions and final branch closure

A fixed count word determines the interleaving of core and wall centers. Mean-value and second-order Taylor bounds give certified lower affine planes for angular constraints on a closed radial box. For instance,

$$
\partial_r D(r,s)=
\frac{s^2-r^2-4}{r\sqrt{((r+s)^2-4)(4-(r-s)^2)}}.
$$

The row generator bounds derivatives/Hessians by rational interval arithmetic, using constant corner bounds when the derivative is singular. Together with radial and angular constraints this yields a necessary affine system $Ax\le c$ on a known coordinate box.

Nonnegative rational multipliers $\lambda$ give $(\lambda^TA)x\le\lambda^Tc$. The exact minimum over a box is determined by the endpoints according to coefficient signs; if this is strictly larger than $\lambda^Tc$, the box is impossible. Nonnegative combinations similarly give tighter coordinate bounds with outward integer rounding. No floating-point LP status is treated as an exclusion: HiGHS only proposes multipliers, which the scripts check with exact integer arithmetic. Logs store the multipliers, endpoint bounds, margins and split choices.

Grouping boxes into hulls is conservative. Intersecting a hull with its original support union and bounding the intersection by a new hull is also conservative; additional support slabs use exact extrema of integer linear forms on the intersection (PCA proposes normals only). Every support transfer and partition is checked. The final four ordered words comprise two competing words and two candidate words (reflection pairs).

Two other checks use nonnegative angle combinations (with full-turn bounds on flow imbalance), or a nonnegative combination $H$ of packing residuals. Since $b(y)\ge b(y)-H(y)$, exact quadratic expansion at any rational reference $X$ gives

$$
b(y)-H(y)=b(X)-H(X)+(e_b-\nabla H(X))^T(y-X)-(y-X)^T Q(y-X).
$$

An exact interval lower bound strictly above $B$ excludes the hypothetical packing represented by the box. Numerical proposals do not need to be stationary.

### 5. Exact local lower bound for the candidate word

Use all 23 centers and their pair-angle constraints to obtain rigorous angular intervals by max-plus closure in the lifted packing, anchor one wall point and relabel consistently with the root. Angles stay unchanged by the lift; original wall radii are in $[B-10^{-9},B]$, and core radii remain in their certified intervals. Exact sine/cosine Taylor bounds give Cartesian intervals of the **original** anchored packing. Wall angle upper bounds may further restrict the original wall radius: $\alpha'(b)=-2/(b\sqrt{b^2-1})<-2/B^2$ for $b\le B$, so a certified upper wall gap $\gamma$ implies $B-b\le B^2(\gamma-a_{\rm lb})/2$ using a certified lower $\alpha(B)\ge a_{\rm lb}$. This is legitimate only for the hypothetical original packing, not for an arbitrary contraction of a lifted packing.

For a feasible anchored vector $y$ and the exact root $x_*$, set $A=J_g((y+x_*)/2)$. Quadraticity gives

$$
g(y)=A(y-x_*),\qquad b(y)-b_*=e_b^TA^{-1}g(y).
$$

For each candidate box choose a rational inverse proposal $N$ and bound $E\ge|I-AN|$ entrywise on the entire midpoint enclosure. Let $w=e_b^TN$. The exact certificate checks positive rows $0<z<w$ and

$$
(w+z)E\le z.
$$

The positive weighted row implies $\rho(E)<1$; then $A$ and $N$ are invertible. The Neumann series bounds $|e_b^TA^{-1}-w|\le z$, so $e_b^TA^{-1}\ge w-z>0$. All 45 original residuals $g(y)\ge0$, regardless of which contacts are tight. Thus $b(y)\ge b_*$, ruling out a strictly better packing. There is also an exact local inverse-row extension covering radius $7/200$ about the nominal vector. This argument does not assume the contact graph is active at the hypothetical packing.

The original final pass starts with 286 branches and processes 24,520 nodes: 7,364 geometric exclusions, 786 empty support intersections, 978 lower-radius certificates, 8,842 splits, and 6,550 contractions. Balance $286+8842-7364-786-978=0$ yields no unfinished final branch. The intermediate pass leaves 67 branches, all partitioned among the three completed final shards. Six archived verification jobs checked all final log arithmetic, including exact multipliers and interval secant bounds without re-running numerical LP proposals. The earlier round-6, 7 and 8 logs verify each previous affine and support transfer. Hence all ten words in the full $13+10$ cover are closed.

If any $R<R_*$ were feasible, the projection/lift would give a covered witness. Every step preserves a child containing a feasible witness, proves impossibility, or establishes $R_1\ge R_*$. The complete final cover closure precludes such a witness. Together with exact attainment, this is the claimed proof of $R_{23}=R_*$, subject to the detailed computational and geometric review.

### Reproduction and review

- [Supplemental revised manuscript](https://github.com/555tery/quandle-orbit-series/blob/c7ab7390c240902eaa965d2e331dbdb4ca3c7790/circle-packing/Disks-21-22-23-revised.pdf)
- [Detailed proof](https://github.com/555tery/quandle-orbit-series/blob/c7ab7390c240902eaa965d2e331dbdb4ca3c7790/circle-packing/certificates/n23/PROOF.md), [original audit](https://github.com/555tery/quandle-orbit-series/blob/c7ab7390c240902eaa965d2e331dbdb4ca3c7790/circle-packing/certificates/n23/AUDIT.md)
- Original [public proof record](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7411565004), [eight-part attachment comment](https://github.com/lefttosolve2/open-math-agents/pull/185910#issuecomment-7412317433)
- [Full download and replay guide](https://github.com/555tery/quandle-orbit-series/blob/f8c20fca2e5afb76a3505ec4e8398a10af4b9421/circle-packing/minmax/N23-replay.md), with pinned [archive integrity verifier](https://github.com/555tery/quandle-orbit-series/blob/74221b40f77c565f8f64412a33bf205de4441847/circle-packing/certificates/n23/verify_unpack_n23.py).

The eight original attachments are independent ZIPs, not raw byte chunks. The replay guide lists every exact size and SHA-256. The fresh integrity check reconstructed 1,119 distinct files (250,194,702 bytes), with all 1,118 original manifest hashes verified; SHA256SUMS itself has SHA-256 e44994f74b942b9c1b8050e062bc523fe57c36e7e474f7354567761e8ff030aa. Do not concatenate the ZIPs or claim the monolithic compressed file was recovered. The exact root data are in n23_focus/portable/local23_data.json.

Use the linked guide and archived n23_round9/replay_all.sh from a fresh verified extraction, with Python assertions enabled and no fast-math. The historical complete replay was run in constituent batches; the wrapper was assembled afterward. Saved outcomes alone are not proof traces.

### Scope and current review

The original audit reports a complete same-source replay of 123,501,444 C++ visits and subsequent exact certificates, not an independent proof. Small-order bounds depend on published results of Pirl (through 10), Melissen (11), Fodor (12,13), and [Ekanayake–LaFountain, Theorem 4.1 (2024)](https://ijpam.uniud.it/online_issue/202451/10%20Ekanayake-LaFountain.pdf) (14); related angular methods appear in [nor's work on 15–20](https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/).

Fresh preparation on 28 December 2026 reproduced the exact local root and extended inverse-row certificate, all three rational tables, full m13 provenance and group/partition/transition checks. Additional fresh search and exact-dual reruns are continuing; full replay counts above are the historical same-source audit. [Preparation report](https://github.com/555tery/quandle-orbit-series/blob/93f40fcb8aeddc45a44a033495f4c0cfef61f1e0/circle-packing/minmax/N23-preparation-audit-2026-12-28.md).

This is an AI-assisted proof candidate, not an externally accepted or Lean-verified result. I request proof recognition only if independent mathematical and computational review verifies it.

Danil Pokulevskii (GitHub: 555tery)
