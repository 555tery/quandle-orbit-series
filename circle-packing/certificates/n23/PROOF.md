# Packing 23 congruent unit disks in a disk

## Completed computer-assisted proof candidate

The proposed exact optimum is the radius of the isolated root described below:

```
5.54520422257485826852338368759715420092797290484433574686697177377767483658263356280715232338154
< R* <
5.54520422257485826852338368759715420092797290484433574686697177377767483658263356280715232538154
```

The endpoints are exact rational decimals (width 2e-90). The computation now has no unresolved branches. This document describes the proof architecture and the reproducibility data. It is an author/AI-assisted computational proof candidate; no external peer review or formal verification is asserted. See `AUDIT.md` for the actual replay scope. In particular, zero pending branches is meaningful only together with sound pruning and complete root-to-leaf coverage. The proof uses published lower bounds for smaller packings (through 14 disks) and Oler's inequality.

## 1. Problem and exact upper bound

Let `b=R-1`. The centers `P_i` of unit disks satisfy `|P_i|<=b` and `|P_i-P_j|>=2`. Let `R23` denote the minimum feasible container radius. Compactness gives existence of a minimizer.

The rational data in `n23_focus/portable/local23_data.json` specify a nominal vector of 45 coordinates (22 center pairs and b), the anchor `P_0=(b,0)`, 33 touching pairs and 12 other boundary points, and an approximate inverse Jacobian. Use the quadratic equations `|P_i-P_j|^2-4=0` for these 33 pairs and `b^2-|P_i|^2=0` for the 12 boundary points. Thus the exact candidate is defined by a square quadratic system, with its unique root in the rational infinity ball of radius 10^-90 about the stored nominal vector. The script `verify_local23.py` checks the contraction map `x -> x-M g(x)`, with exact rational residual and derivative bounds, as well as every inactive constraint. Consequently the root is a feasible packing and R23 <= R*. No assumption of uniqueness of the globally optimal packing is needed.

## 2. Normalize a hypothetical strictly better packing

Assume R23 < R*. Enlarge such a packing to a radius R1 in `(max(R23,R*-10^-10),R*)`, and let b1=R1-1. For b>2 define q=b-4/b. If a center has radius r>=q, moving it along its ray to radius b does not reduce any distance to another center of radius s<=b. Indeed the change in squared distance is `(b-r)(b+r-2s cos(theta))`; initial separation at least 2 gives `b+r-2s cos(theta) >= b+(4-s^2)/r >=0`. Do this sequentially. All remaining centers have radius <=q. Now lift only the boundary points to `B=R0-1`, where `R0=5.5452042226`. Pair distances do not decrease, q is increasing, and the movement of any lifted center is <10^-9. The lifted packing belongs to the fixed-radius search, with original wall radius in `[B-10^-9,B]`. Thus ruling out such lifted counterexamples is sufficient; it is not necessary to rule out the actual optimal packing at R0.

At B, any normalized core has at most 18 centers by Oler's inequality `k<=1+pi*q^2/(2 sqrt(3))+pi*q/2<19`, and 15 wall points cannot fit because `15*alpha>2*pi` for `alpha=2 asin(1/B)`. The exact checks in `verify_tables.py` establish these numerical inequalities. The possible profiles are therefore precisely covered by m=5,...,14 (not all need actually be feasible).

## 3. Certified angular reduction

Order the k core centers by angle, using arbitrary order in case of a tie. For an origin center use an arbitrary angle and check the radial distance condition. Rotate and relabel so core 0 is minimal in radius; reflection allows r1<=r_(k-1). These choices retain a representative of every packing. Define `D(r,s)` by the cosine law for `|r-s|<2<=r+s`, zero for `|r-s|>=2`, and reject `r+s<2` as impossible. The wall exclusion halfwidth is `h(r)=D(r,B)`; it is zero for r<=B-2 and monotone on [0,q]. For each oriented arc i->j define wrap w=1 if j<i and zero otherwise. Let p_i be the integer prefix count of wall centers before core i, with p_0=0, p_(i+k)=p_i+m. Its intervening wall count is c=p_j-p_i+w*m. Then

```
theta_j-theta_i+w*2*pi >= D(r_i,r_j),
if c>0: theta_j-theta_i+w*2*pi >= h(r_i)+h(r_j)+(c-1)*alpha,
2*h(r_i)+(m-1)*alpha <= 2*pi.
```

These are necessary conditions; their use for exclusion does not rely on their sufficiency. For radii in an interval box, the minimum of the four corner lower bounds of D is valid: for fixed s>0 the cosine argument is `r/(2s)+(s^2-4)/(2sr)`, increasing when s<2 and convex when s>=2, so its maximum is at an endpoint. Repeat with the other variable. The zero and impossible cases are treated conservatively in the table generator. All lower angle entries are integer-scaled rational Taylor certificates for cosine, using exact Machin bounds for pi. Use an upper bound on the full turn and lower bounds on alpha and h. The 128,256,512 tables were regenerated exactly and compared to the stored arrays.

Other necessary radial inequalities are the triangle condition r_i+r_j>=2, the sorted-radius bounds from the published optimal smaller packings, and `sum_(i in J) r_i^2 >= |J|(|J|-1)/2` for any subset J. The latter follows by comparing the second moment of the union of |J| disjoint unit disks to the centered disk of the same area: the union's moment is pi*sum r_i^2+|J|*pi/2 and the centered disk's moment is pi*|J|^2/2. The implementation rounds bounds outward. The exact lower-radius constants in the rank driver are center radii (container radii minus 1), truncated down.

## 4. Complete global search by integer difference constraints

The search stores closed radial intervals and upper integer bounds C_ij on p_j-p_i. It never assumes that success of its propagation proves feasibility. Let W_ij be lower bounds on theta_j-theta_i in scaled angular units; a positive cycle contradicts feasibility. The min-plus graph C represents the upper count bounds; a negative cycle contradicts feasibility. A third max-plus graph T bounds differences of s_i=theta_i-a*p_i, where a is a certified lower angular gap. The feedback rules

```
T_ij >= W_ij-a*C_ij,
C_ij <= floor((-W_ji-T_ij)/a),
W_ij >= T_ij-a*C_ji
```

are necessary for all feasible witnesses. Bounds from the two kinds of oriented arc constraints above further strengthen these matrices. Floyd closure combines inequalities along paths; a forbidden signed diagonal is a certificate of inconsistency. A fixed-count matrix reduces to the explicit oriented angular graph. Radial shaving uses necessary lower angle bounds over closed subintervals and upper angles from the closure. A rejected subinterval is removed only by a strict contradiction; the retained closed endpoint is conservative. Radial branches share their midpoint. Integer count branches partition p_j-p_i <= floor(mid) or >= floor(mid)+1, so no count assignment is lost. Directed branching changes only which variable is split. All accepted root/refinement rejections use integer inequalities; floating point in mode 2 only ranks branch choices.

Root checkpoints at grid128 and all terminal refinements are supplied. All ten profiles have exhausted root frontiers. For m=12 and m=14 their terminal covers were fully refined and excluded. For m=13, every root terminal was transferred to grids256 and512, keeping count matrices and multiplying radial endpoints by the grid ratio. At grid512 the complete cover consisted of 2,467,169 boxes in ten ordered count words. This is a complete *necessary-condition cover*, not a set of feasible packings. The provenance scripts check all source hashes, split balances and contiguous disjoint index ranges. All root and refinement kernel executions have been replayed with exact matching output arrays; see AUDIT.md. This is a same-source replay, not an independent verification of the kernel.

## 5. Finite exact affine exclusion of the remaining cover

For fixed count words the oriented constraints are affine in the angular variables and nonlinear only in radii. The mean-value and second-order Taylor formulas give certified lower affine planes on each radial rectangle, using rational interval derivative bounds for D and h. Their first derivatives, for example, are

```
partial_r D = (s^2-r^2-4)/(r*sqrt(((r+s)^2-4)*(4-(r-s)^2))).
```

The scripts use constant corner bounds if the derivative formula is singular. The Hessian bounds in `curvature.py` follow by differentiating this expression. All planes are rounded in the conservative direction. Together with angular, rank, radial and moment inequalities they form a necessary system `A x <= c`, with closed coordinate bounds.

For nonnegative rational multipliers lambda, feasibility implies `(lambda^T A)x<=lambda^T c`. The minimum of the left side over a coordinate box is obtained exactly at signed endpoints. A strict positive margin excludes the whole box. Similarly a nonnegative combination can certify a tighter coordinate bound by minimizing or maximizing the residual linear form over the known box; the accepted integer endpoint is rounded outwards. HiGHS only proposes the multipliers; each acceptance is an exact integer inequality. No numerical solver status by itself excludes a region. Each proof log stores multipliers, margins, new bounds and split endpoints.

Grouping several boxes into a hull is conservative. Intersecting a hull with its original support union and taking a new bounding box preserves all points in the intersection. Additional slabs d*x between exact extrema over this union preserve radial correlations; PCA proposes integer normals only. Thus every group exclusion/contraction and all subsequent splits preserve completeness. The four final ordered words were two competitors (a reflection pair) and two candidate words. All ten ordered words are now closed in the inherited complete cover.

Two optional stress tests are also used: sum true angular inequalities with nonnegative weights, bounding any angle-flow imbalance by the upper full turn; or take a nonnegative rational combination F of actual quadratic packing inequalities g>=0 at any rational reference X. Since b(y)>=b(y)-F(y), exact quadratic expansion yields a lower bound `b(X)-F(X)+(e_b-grad F(X))^T(y-X)-(y-X)^T Q (y-X)`. Exact interval evaluation above B excludes a competitor box. Numerical reference/weight proposals need not be exact stationary points. Their accepted bounds are replayed exactly.

## 6. Secant certificates for the candidate word

The full interleaving of core and wall points is determined by the fixed word. All 23 pair-angle constraints supply rigorous angular enclosures using max-plus closure. Exact Taylor bounds on sine and cosine turn them into Cartesian intervals for the original (before wall lift) normalized packing, using wall radii in `[B-10^-9,B]`. Anchor a wall point and relabel consistently with the algebraic contact data. Reflection and outer cyclic relabelings are allowed because all constraints are invariant under them.

For any such feasible vector y and the exact candidate x*, let A=J_g((y+x*)/2). Quadraticity gives the exact secant identity `g(y)=A(y-x*)`. If the last row of A^-1 is nonnegative, then `b(y)-b* = e_b^T A^-1 g(y) >=0`, since all the original packing inequalities have their feasible sign, regardless of which contacts remain tight. The inverse-row certificate uses a rational proposed inverse N, positive row w=e_b^T N, and nonnegative entrywise bound E>=|I-A N| over the entire midpoint box. A positive row z<w satisfying `(w+z)E<=z` implies rho(E)<1 by the weighted norm and bounds the error of the inverse row by z via the Neumann series. Hence `e_b^T A^-1 >= w-z>0`. Every accepted inequality, including the Cartesian interval bounds and the inverse majorant, is checked exactly. This certifies R>=R* without requiring the lifted configuration to be infeasible at R0. A previously verified local ball of radius .035 is also available.

## 7. Closing the proof

Assume the geometric reductions, table generation, pruning and coverage chain in sections 2–6 are sound. Any hypothesized packing at R<R* has a lifted representative in a covered root branch. Every step either transfers the branch into a complete set of children, rejects it by a necessary inequality, or certifies R1>=R*. All final branches are closed, so such a representative cannot exist. This proves R23>=R*. Combined with section 1 it gives R23=R*.

The new final pass processed 24,520 nodes from the 286 previously open branches. It produced 7,364 geometric exclusions, 786 empty support intersections, 978 lower-radius certificates, 8,842 splits and 6,550 contractions. The exact branch balance is 286+8842-7364-786-978=0. All six final replay jobs independently checked the stored dual combinations and other certificate arithmetic without rerunning numerical LP proposals. The global argument does not claim uniqueness of the optimum modulo symmetries, and does not depend on optimizing N=30 or on the unfinished wall-promotion conjecture.

## References and credit

The numerical packing is not a new record; the contribution claimed for review is the proof of global optimality. The local certificate archive records its numerical seed from MinMax Arena (Sigmoid with Codex): https://minmaxarena.com/en/problems/circle-circle-packing/p02-n23-v1 . Packomania: https://www.packomania.com/cci/ . Smaller-packing lower bounds rely on the published results of Pirl (through 10), Melissen (11), Fodor (12,13), and Ekanayake–LaFountain, *Tight partitions for packing circles in a circle*, Italian Journal of Pure and Applied Mathematics 51 (2024), 115–136 (14). Oler's packing inequality is used for the initial core size bound. The angular budget and related computational reductions have antecedents, including https://nor-blog.pages.dev/posts/2026-10-11-circle-in-circle-packing-15-20/ . No claim of literature priority for these individual ingredients, or of a first proof of N=23 without a separate priority audit. Research history: https://github.com/555tery/quandle-orbit-series/issues/113 .
