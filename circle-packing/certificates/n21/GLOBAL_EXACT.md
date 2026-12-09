# Candidate complete computer-assisted proof: optimal packing of 21 unit disks

**Status:** all global cases and local algebraic certification stages have been executed in the research environment, with exact rational bounds and integer max-plus operations. The new results supersede the partial status in `README.md`. This is a candidate complete proof, pending independent reproduction and code/mathematical audit, not a formally verified or independently accepted theorem. No priority claim. The full consolidated replay driver was assembled after the component runs and has not itself been run end-to-end.

## Result
Let b* be the last coordinate of the unique root of the 37 quadratic equations specified below in the explicit rational sup-norm ball given by `local_exact_data.json` (`x`, `root_eps=10^-18`). Then the claimed exact global optimum is **R21 = 1+b***. A further contraction in `refine_root.py` gives the rational interval

```
5.25231747501024229154603216808305164184790306156466939657243741739
< R21 <
5.25231747501024229154603216808305164184790306156666939657243741739
```

Width 2e-48. This is an isolating system with an explicit rational ball, not a univariate minimal polynomial. The published best-known ratio is 5.2523174750 ([Packomania](https://www.packomania.com/cci/cci.html)); this proof candidate concerns optimality of the known construction, not an improvement of its radius.

## 1. Global layer projection and enumeration

Take b in [4.2523174750,4.2523174751]; a putative smaller-radius counterexample can be put in a container of radius 5.2523174750 first, since b* exceeds that value. Define q=b-4/b. If q<=r<=b, projecting that center radially to b does not decrease any squared separation below 4: for another radius s<=b and angular difference theta, the change is (b-r)(b+r-2s cos theta), and separation gives 2rs cos theta<=r^2+s^2-4. Thus the second factor is >=b-(b^2-4)/r>=0. Successive projections are valid. At b above 4, q is positive. The resulting outer count m is at most 13 by 2asin(1/b) spacing, and the inner count k=21-m is at most 13 because q<3.3284 and the proven optimum for 14 unit disks exceeds 4.3284. The smaller-order lower bounds used by the code are the exact classical results for n<=14, conservatively rounded down (see `LOW_RAD` in solve.py; [Packomania table and references](https://www.packomania.com/cci/cci.html); F. Fodor, *Packing of 14 congruent circles in a circle*; Ekanayake–LaFountain 2024). These published lower bounds are dependencies, not re-proved here.

The outer points are inserted among k cyclically ordered inner points. All weak compositions of m into k gaps are enumerated modulo cyclic shifts and reversal. When an inner point is the origin, its angular label can be arbitrary. The sorted dihedral representatives for each of six profiles are checked against the saved data in `audit_global.py`.

Any projected packing at b<=B=4.2523174751 maps to one at B with the same inner radii/angles and same cyclic composition: move the outer points radially to B, keeping angles. Their mutual distances increase and their distances to every inner point are nondecreasing since the outer radius is at least the inner radius. The core radius q(b) is increasing in b. The projection and mapping preserve existence, not arbitrary contact relations.

## 2. Rational angular feasibility tests

Let H_i be the minimum separation angle between inner radius r_i and B, zero for B-r_i>=2. Let delta(r_i,r_j) be the pair separation angle (impossible radial pairs are handled conservatively). Alpha is the outer minimum angle. For every oriented inner-to-inner arc containing C>=1 outer points, the lifted gap must be at least H_i+H_j+(C-1)alpha; also every inner pair must satisfy its minimum angle, and the full-turn inequalities 2H_i+(m-1)alpha<=2pi and m alpha<=2pi hold. Only necessity is needed for exclusion; the proof does not rely on sufficiency of the reduced graph.

On an interval box for the radii, lower-bound each angle using the minimum of the four corner angle bounds. The cosine-law expression has no strict maximum in either radial coordinate in the positive quadrant (the derivative changes from negative to positive, if it changes sign at all); thus the maximum lies at a corner, with zero/invalid endpoints handled conservatively as in the code. H is increasing on [0,q]. Integer angles are rounded down by rational checks of cosine Taylor bounds. Machin alternating sums bound pi above, so subtracting a rational integer upper bound on 2pi in wrap edges is conservative. A positive cycle in the resulting lower-weight difference graph excludes the entire radial box. No floating-point angle alone excludes anything.

Necessary radial tests: any pair has r_i+r_j>=2; the j smallest radii have maximum radius at least the known optimal center radius for j disks, and sum of squares at least j(j-1)/2. The latter follows by integrating |x|^2 over j disjoint unit disks and comparing with the centered disk of equal area. Grid rounding is directed outward. The safe origin simplification replaces a center by the origin if all other inner radii are guaranteed >=2 (outer radii already exceed 2), preserving existence; it need not preserve the original configuration. The angular label of the replaced point can be retained.

## 3. Five profiles excluded; sharper propagation

For a closed lower-weight matrix W, theta_j-theta_i lies between W_ij and -W_ji. For an oriented arc i->j, use upper bound U=-W_ji+tau_upper if j<i, otherwise -W_ji. The complement gives the other upper bound on the smaller pair angle; for C>=1, H_i+H_j<=U-(C-1)alpha. `propagate_layers.py` uses these necessary upper bounds to reject halves (or longer prefixes/suffixes) of one radial interval using corner angle lower bounds. All discarded halves have an explicit violated necessary condition; remaining halves retain the shared split endpoint. Recompute after shaving; if unresolved, split the widest dimension. A terminal box or a nonempty unprocessed stack is not an exclusion.

Coarse table grid = 256, angle scale = 10^8. The same table used at b=4.2523174750 was re-certified directly at B=4.2523174751 by `certify_lift.py`: all 33,153 upper-triangular pair entries, all boundary entries, alpha, tau, and integer radial/moment thresholds were checked rationally. Thresholds were unchanged; the origin test was checked separately. Thus identical integer search trees exclude the five profiles at the larger B, not merely at the original lower radius. The new propagation run closes all previously unresolved classes:

| m+k | classes | excluded at B |
|---|---:|---:|
|8+13|4950|4950|
|9+12|7105|7105|
|10+11|8524|8524|
|11+10|8524|8524|
|12+9|7105|7105|

For a 120-class 11+10 test, new propagation reduced visited nodes 1,423,694 -> 210,360, and wall 0.628 -> 0.213 s (warmed Numba, not an independent benchmark). The saved arrays, not timing measurements, are the relevant results. The 10+11 full-budget uncheckpointed run timed out; it is not counted. Checkpointed subsequent runs closed every class.

## 4. Global localization of the last profile

The independent larger-radius cover in `upper_cover/` starts directly at B; it excludes 4943 of 4950 dihedral 13+8 classes. The seven remaining classes have 38,320 terminal boxes on a 1024-subdivision radial grid, all with an origin center after the safe origin replacement. There is no unprocessed stack. Deleting its angular label merges adjacent gaps; every remaining profile has pattern (1,2,2,2,2,2,2). Rotating and reflecting with the unique single gap as anchor yields 976 unique seven-radius boxes. It suffices to study these modified packings, since any smaller-radius feasible original packing would yield one.

`upper_cover/localize.py` refines that cover **at B itself**, rather than transferring an enclosure built at a smaller radius. It uses scale 10^16 with rational cosine bounds and proves that every possible representative lies within 10^-8 of the nominal radial vector (the center values are explicit rational lower square-root approximations from `upper_certificate.json`). It visited 407,302 nodes, stopped with 596 wholly contained boxes, and no terminal or unprocessed boxes. The actual feasible radial set is a subset of this certified cover. This localization is stronger than the earlier finite-radius exclusion and is the key to exact optimality.

`upper_cover/angle_localize.py` then uses all 20 noncentral vertices in the correct cyclic interleaving, fixes the first outer point's angle to zero, and closes the full interval difference graph. It obtains rational upper/lower lifted angles; the maximum angular interval width for the 19 relevant vertices is <8.177e-8. Taylor polynomials with rational Lagrange remainders and the bound |sin'|,|cos'|<=1 convert the enclosures to Cartesian bounds. The thirteenth isolated outer point is not needed for the lower bound. For the 19 relevant centers at the original b in the specified range, and b itself, the sup-norm distance to the nominal vector x is <2.596e-7, hence inside the certified local radius 1e-5. Outer angles were bounded at B; their original Cartesian coordinates use b, not B.

## 5. Exact local algebraic certificate

Number the seven noncentral inner centers 0..6 cyclically; label the consecutive outer chain 7..18 with outer 7 fixed at (b,0). The remaining centers are the origin and a lone outer disk in the single gap. Unknown vector z consists of 14 inner coordinates, 22 coordinates of outer centers 8..18, and b, hence dimension 37. Define F(z) by these quadratic polynomials:
- seven inner contact gaps ||p_i-p_j||^2-4 for (0,1),(0,6),(1,2),(2,3),(3,4),(4,5),(5,6);
- eight inner-to-chain contact gaps for (0,9),(1,11),(2,12),(2,13),(3,14),(4,16),(5,18),(6,7);
- eleven chain contact gaps (7,8),...,(17,18);
- eleven boundary equations ||p_i||^2-b^2 for i=8,...,18.

For every feasible projected packing these first 26 polynomials are nonnegative, and the last 11 are zero, whether or not its contacts actually coincide with the candidate contacts. At the candidate root all 37 vanish.

`local_exact.py` constructs x from rational coordinates, and M from a rounded approximate inverse of J=DF(x). All subsequent tests on M, x, F and J use exact Fraction arithmetic. The derivative Lipschitz bound in induced infinity norm is L=16, from the integer quadratic coefficients. We verify ||M||_inf<4.772, ||I-MJ||_inf<9e-13, ||I-JM||_inf<1.15e-12, ||MF(x)||_inf<4.24e-19. The map z->z-MF(z) contracts the closed ball of radius rho=1e-18 about x into itself, because eta=||I-MJ||+||M|| L rho<1 and ||MF(x)||+eta rho<=rho. M is invertible; therefore there is a unique exact root z* in the ball. The explicit rational ball and equations define algebraic b*. `refine_root.py` certifies a nested radius-1e-48 ball by three rational approximate Newton corrections and the same contraction test; uniqueness in the original ball identifies the root.

At this root, the 26 contact gaps vanish and the 12 chain boundary conditions hold. All other pair gaps are strictly positive (certified lower margin >0.694 on squared distance minus 4), using the root ball and a fixed exact rational unit direction for the 13th outer center; the origin and all seven core centers fit. Thus the exact root supplies a valid 21-circle packing.

For local optimality let z be any feasible vector in the radius-eps=1e-5 ball about x, and define A=integral_0^1 DF(z*+t(z-z*))dt. Then F(z)=A(z-z*) and ||I-AM||_inf<=eta_R=||I-JM||+L eps||M||<0.000764. In particular A is invertible. With w=e_b^T M, the last row of A^-1 differs from w in l1 norm by at most ||w||_1 eta_R/(1-eta_R)<0.000482. The smallest of the first 26 entries of w exceeds 0.003358; hence the corresponding entries of e_b^T A^-1 are strictly positive. Because the last 11 components of F(z) vanish, we have

b(z)-b* = e_b^T A^-1 F(z) >= 0.

This is a neighborhood certificate for exact inequalities, not just a floating KKT or Hessian check. It does not assume contacts remain active. No strict claim about all optimal full packings is made, since two disks may be rattlers.

## 6. Combine

Suppose a packing had R<1+b*. Enlarge the container to at least 5.2523174750 if needed (still less than 1+b*). Project its outer layer at its actual radius, then map to B to use the global interval exclusions/localization. The first five layer profiles are impossible. In the last profile the origin reduction, rotation/reflection, and angle localization put its original-radius 19-center subframework into the local ball. The local inequality gives b>=b*, a contradiction. The exact root itself is feasible. Consequently the described proof chain, if independently validated, establishes exact global equality R21=1+b*.

## Replay / audit

Python 3, numpy, numba, mpmath. Use `NUMBA_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1`. From this directory:
1. `python certify_lift.py` certifies the stored coarse bounds at B. `python replay_global_exact.py` recomputes all five global exclusions, using precisely the certified table. The consolidated driver is new, not yet run in this exact form; its component searches were run, see saved NPZ and `audit_global.py`. A full replay may take several minutes.
2. `cd upper_cover; python build_tables.py; python replay_cover.py` rebuild the higher-radius 13+8 cover. Check seven classes, zero unprocessed, 976 unique boxes. `python localize.py` proves radial localization; check zero terminal/unprocessed. Then return to parent.
3. `python local_exact.py; python refine_root.py` independently construct/verify the exact algebraic root and local inequality. `cd upper_cover; python angle_localize.py; cd ..` completes the coordinate localization; check max_error < local_eps.
4. `python audit_global.py` checks the stored completed-class bookkeeping. It does not replace replay of the interval trees. Earlier lower-radius `adaptive_*.npz` files in the parent directory are historical and are not used in this exact proof. The `upper_cover` results at the larger B are used instead.

All main local verification inequalities are rational, all global branch tests are exact integers with certified rational angle tables. The numerical inverse and initial candidate only propose rational data; verification is exact. Remaining work is independent replay, scrutiny of the pruning lemmas and implementation (including Numba integer bounds, array/stack sizes, and coverage), and literature/priority audit. No Lean formalization has been attempted.
