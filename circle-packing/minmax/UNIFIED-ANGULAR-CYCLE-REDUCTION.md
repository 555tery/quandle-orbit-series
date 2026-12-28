# Unified angular-cycle reduction for circle packing (21, 22, 23)
Date: 2026-12-28. Research note, not a new independently reviewed proof or a replacement for the archived global certificates.

## Exact global reduction

Let b=R-1>2 be the radius available to centers of unit disks, and q(b)=b-4/b. The established radial projection lemma moves centers with radius at least q(b) to b without decreasing pair distances below 2. The resulting normal form has m wall centers and k=n-m core centers, with core radii in [0,q(b)]. Non-strict upper bounds are harmless: a configuration satisfying them is itself feasible. For 21–23 we have m>=2 and k>=1 from the existing bounds. Use arbitrary angular labels for an origin and consistent cyclic order for ties.

For nonnegative radii r,s, reject if r+s<2. Otherwise define D(r,s)=0 when |r-s|>=2 (including the admissible zero-radius cases), and D(r,s)=acos((r²+s²-4)/(2rs)) otherwise. This is the exact required minor angular separation. Put T=2π, a=D(b,b), h_i=D(r_i,b). Let c_i be the number of wall centers in the cyclic gap from core i to i+1, a weak composition of m, and c_ij the sum of these counts on the forward arc i→j. Let w_ij=1 if j<i, 0 otherwise, for distinct indices.

**Theorem (exact angular elimination).** At specified b, radii and count word, a packing exists in the normal form if and only if:
1. every radius pair can attain distance >=2 (r+s>=2);
2. m a<=T and 2 h_i+(m-1)a<=T for every i;
3. the complete k-vertex directed graph with edge weights
   W_ij = max(D(r_i,r_j), h_i+h_j+(c_ij-1)a if c_ij>0 else 0) - w_ij T
   has no strictly positive directed cycle.

Thus fixed-word angular feasibility is exact at point radii, not merely an angular relaxation. It is polynomial to check (max-plus Floyd closure, O(k³)); no angles need be searched. The earlier triple graphs, corner bounds, affine planes and support hulls are conservative interval implementations, not themselves equivalent at finite box width.

**Proof.** Index the full cyclic word of n centers; an arc u→v carries weight d_uv-w_uv T with the relevant exact separation d_uv (a, h_i or D). Full difference inequalities theta_v-theta_u>=weight are feasible iff every directed cycle has nonpositive weight. The inequalities from consecutive arcs also force the prescribed order (weakly) and total gap T. For every unordered pair both directed inequalities enforce minor-angle separation. This works with zero-radius labels and equal angles.

Necessity of (2) follows by summing consecutive wall spacings, and by starting at a core, traversing the m walls in order, and returning to that core. Necessity of (3) follows by using direct core arcs or the monotone chain through all intervening wall centers.

For sufficiency compress any directed cycle in the full graph. A wall-only cycle of winding u>=1 has at most um edges (unwrapped wall positions increase along the cycle), so weight <=u(ma-T)<=0. Every other cycle decomposes into direct core arcs and wall-only internal paths between core vertices. For distinct endpoints i,j, the path's winding is w_ij+u, u>=0. It visits at most c_ij+um wall occurrences, by strictly increasing unwrapped ranks. For c_ij>0, the path weight is therefore at most
 h_i+h_j+(c_ij-1)a-w_ij T+u(ma-T)<=W_ij.
For c_ij=0, a path with wall vertices must have u>=1. Its weight is at most
 h_i+h_j+(m-1)a-T-w_ij T+(u-1)(ma-T)<=-w_ij T<=W_ij,
using the average of the two core bounds in (2). A path from a core back to itself through wall vertices similarly has at most um wall occurrences, u>=1, and weight <=2h_i+(m-1)a-T+(u-1)(ma-T)<=0. Direct core arcs are bounded by W. Consequently every full cycle is nonpositive, since its compressed core walk is nonpositive. Standard difference-constraint feasibility produces angles for the full word. QED.

This also gives an exact one-dimensional scalar cycle functional: for simple directed core cycles C let w(C)=sum w_ij>=1. Write L_ij=W_ij+w_ij T. Set
 L(b,r,c)=max(ma, max_i[2h_i+(m-1)a], max_C sum_C L_ij/w(C)).
If k=1 omit the last maximum. Then at admissible radii a packing exists iff L<=2π. A positive cycle separates an infeasible candidate and is a certificate, not a statistical predictor. One need not enumerate cycles: detect positivity at T directly, or compute maximum cycle ratio by decision/parametric optimization.

Normalize r_i=x_i q(b), x_i∈[0,1]. For all admissible radii the required angles are nonincreasing in b: core-core distances at fixed angles scale by q(b), wall-wall angles decrease, and the wall-core cosine threshold (for x>0) is 1/(2x)+x q(b)/(2b), increasing in b. If x=0, the core-wall requirement is satisfied for b>2. Pair admissibility is also monotone. Consequently the same compact normalized radial box [0,1]^k can be used across test radii. This proves an exact equivalence to radii/count-word optimization (and b), not global convexity.

## One exact local criterion

For quadratic contact residuals g (pair squared distance minus 4; wall b²-minus-squared-radius), after anchoring a wall point and using projected wall equalities, let x* be an exact attained root and y an admissible configuration. Quadraticity gives
 g(y)=A(y-x*), A=J_g((y+x*)/2).
If A invertible and the row e_b^T A^{-1} is nonnegative on all inequality residuals, then b(y)>=b*. Entries for equality residuals are irrelevant. Uniform rational inverse-row bounds on boxes (including a weighted Neumann certificate) certify this directly without assuming contacts are tight in y.

n=21: existing 37-variable subframework, 26 pair residuals and 11 wall equalities; archived local inverse-row certificate directly instantiates this criterion. The center-collapse and extra wall removal require the existing global localization, not a generic argument.
n=22: 43-variable Cartesian framework (22 centers, one anchored, plus b), 31 pair residuals and 12 wall equalities. The existing proof uses a scalar F(p,R), 30 independent distances, F_p<0 and F_R>0. On the IFT chart, replacing the distance coordinates p by squared residuals s_j=p_j²-4 gives positive derivatives db/ds_j=-F_p/(2p_j F_R), db/dF=1/F_R, at the root. The IFT construction ensures nonsingularity of the square Cartesian Jacobian at the candidate. Continuity implies a neighborhood with positive inverse-row entries for the pair residuals, but the common Cartesian interval secant verifier has NOT yet been run for the actual n=22 hull. Existing scalar monotonicity is a valid alternative instance of the same local dual principle.
n=23: existing 45-variable framework (33 pair and 12 wall residuals) directly instantiates the weighted inverse-row criterion, including the 978 final certified global-cover leaves.

## Test and next implementation

A deterministic exact-integer test compared full versus reduced max-plus systems on 20,000 synthetic instances (k=1..10, m=2..14; arbitrary symmetric nonnegative core weights, wall clearances, integer turns and random count words). 2,013 feasible, 17,987 infeasible, zero disagreements. This is a regression test of the graph elimination, NOT a replay of any packing or a proof of the theorem; the proof is above. See unified_cycle_test.js.

Recommended common engine: count-word enumeration with symmetry; interval lower bounds of the exact cycle functional, exact nonnegative rational dual multipliers to certify radial boxes, optional moment/small-order radial constraints, and a single local quadratic inverse-row checker. The useful next experiment is to take the same frozen global covers, first validate the exact reduced/full graph agreement on radial samples and the n=22 local secant checker, then attempt to compress exclusions to large regions with certified affine or quadratic cycle envelopes. Measure count words, number of boxes, number/size of certificates, full replay time and exact final closure against each existing solver. Do not report speedup until measured. A purely analytic proof without radial subdivision would require a uniform lower bound over *all* radii and *all* count words (or a rigorous localization into attained contact charts). This note has not obtained that bound. The existing global coverage remains essential.

Inputs: [N21](https://github.com/555tery/quandle-orbit-series/blob/83ea8716aa55a27dd55135a9d9b65e8733be571a/circle-packing/minmax/P02-N21-submission.md), [N22](https://github.com/555tery/quandle-orbit-series/blob/6cdd344093cf4b47e0cc8c24234d61cdbc585021/circle-packing/minmax/P02-N22-submission.md), [N23](https://github.com/555tery/quandle-orbit-series/blob/ea2f8414ff4916ee9ff3b9f76264ac3616919650/circle-packing/minmax/P02-N23-submission.md).
Context: angular geometry has substantial prior art, e.g. [Fodor, n=13](https://www.emis.de/journals/BAG/vol.44/no.2/b44h2fod.pdf); verified structural optimality and interval acceleration are established in [packing in a square](https://doi.org/10.1007/s10898-021-01086-z). No novelty claim is made for graph elimination, interval branch-and-bound, or contact duality.
