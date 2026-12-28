# P02, n = 21: computer-assisted optimality proof candidate for the classical Reis packing

**Claim.** The exact realization of the classical Reis configuration for 21 equal disks in a disk is globally optimal: no such packing exists in an enclosing disk of radius smaller than the algebraically specified value $\rho_{21}$, and a packing attaining that value exists. I submit this computer-assisted proof candidate for independent review. The original configuration is credited to George E. Reis (1975) by [Packomania](https://packomania.com/cci/cci.html). I claim its optimality certificate, not discovery of the configuration or ownership of the numerical record, currently held on MinMax by joegun based on Joost de Winter's refinement.

**Normalization and exact value.** Let $R_{21}$ denote the minimum radius of a disk containing 21 unit disks with disjoint interiors. In the normalization of P02, the optimal common radius is $r_{21}=1/R_{21}$.

The claimed exact value is $R_{21}=\rho_{21}:=1+b_*$, where $b_*$ is the last coordinate of the isolated real root of the 37-variable quadratic system specified below, in the rational isolating ball given by `local_exact_data.json`. The root bracket for $\rho_{21}$ is

```text
5.25231747501024229154603216808305164184790306156466939657243741739
< rho_21 <
5.25231747501024229154603216808305164184790306156666939657243741739
```

Equivalently, in P02's units, reciprocal interval arithmetic gives the outward-rounded enclosure for $1/\rho_{21}$:

```text
0.1903921468490535119688089730573394246880386643636452
< 1/rho_21 <
0.1903921468490535119688089730573394246880386643637178
```

The isolating system, not the rounded decimal, defines the proposed optimum. I do not claim a new numerical record or uniqueness of the full packing.

### Proof outline

**1. Reduction and exhaustive coverage.** With $b=R-1$, centers satisfy $\|P_i\|\le b$ and $\|P_i-P_j\|\ge2$. Let $q=b-4/b$. A center with radius in $[q,b]$ can be moved outwards along its ray to $b$ while preserving feasibility: the change in squared separation from a second center of radius $s$ and angular separation $\theta$ is $(b-r)(b+r-2s\cos\theta)$, nonnegative by the pairwise separation inequality. At the rational test radius $R_0=5.2523174751$, the outer-layer spacing bound $m\,2\arcsin(1/(R_0-1))\le2\pi$ and the known 14-disk lower bound restrict the number of boundary disks to $8\le m\le13$. For $B=R_0-1$, the rational bound $28/B>44/7>2\pi$ rules out $m\ge14$, since $\arcsin(1/B)\ge1/B$. Also $q(B)<3.311654<3.3284<R_{14}-1$ by [Ekanayake and LaFountain (2024), Theorem 4.1 and its associated optimal-radius calculation](https://ijpam.uniud.it/online_issue/202451/10%20Ekanayake-LaFountain.pdf). Conservative smaller-order lower bounds from the cited literature are also used in pruning.

For a hypothetical packing with $R<\rho_{21}$, first enlarge its container if necessary to a radius in $[5.2523174750,\rho_{21})$, project at its actual radius, and then lift only the boundary centers to radius $R_0-1$. This preserves feasibility of the lifted witness, with inner radii, angles and the cyclic order unchanged. The implication is one-way: it does not claim an arbitrary lifted feasible packing can be contracted. The proof carries the same projected witness at its actual enclosing radius back into the local ball using the certified angle and radial bounds.

Enumerate all weak compositions of $m$ among the $21-m$ cyclic inner gaps modulo rotation and reflection (equal angles are given any consistent cyclic order; an origin center can be assigned an arbitrary angular label). Conservative rational lower angle bounds give integer difference constraints. A positive cycle excludes the entire interval box; no floating-point optimizer is used to certify an exclusion. The five profiles with $m=8,9,10,11,12$ are eliminated, all 36,208 composition classes. For $m=13$, 4,943 of the 4,950 classes are eliminated. In each of the 38,320 remaining coarse boxes, the search identifies one inner center that may be moved to the origin: every other center has radius at least 2, both at the test radius and the original radius. This preserves feasibility, not the original packing. Delete the replaced center's angular label and merge adjacent gaps. Relabel up to rotation and reflection using the unique gap containing one boundary center, yielding the word (1,2,2,2,2,2,2) and the 976 distinct seven-radius boxes. Fine refinement retains 596 localized boxes, with no unresolved frontier. At $B=R_0-1$, angular closure bounds all 20 noncentral directions relative to the first outer-chain center, and these same directions apply to the original-radius projected packing. Use the original wall radius $b\in[4.2523174750,4.2523174751]$ to reconstruct the Cartesian coordinates; drop the origin and lone boundary center in the single gap, and rotate the first of the twelve retained boundary centers to $P_7=(b,0)$. In sup norm, the resulting 19-center subframework and $b$ lie within $2.596\times10^{-7}$ of the certified nominal framework. The radius of the exact local certificate is $10^{-5}$.

**2. Exact attainment.** Label seven noncentral inner centers $P_0,\ldots,P_6$ and twelve consecutive boundary centers $P_7,\ldots,P_{18}$, putting $P_7=(b,0)$. The variables are the 14 inner coordinates, the 22 coordinates of $P_8,\ldots,P_{18}$, and $b$.

Define $G$ by the 26 quadratic distance equations $\|P_i-P_j\|^2-4=0$ on the following pairs:
- (0,1), (0,6), (1,2), (2,3), (3,4), (4,5), (5,6);
- (0,9), (1,11), (2,12), (2,13), (3,14), (4,16), (5,18), (6,7);
- (7,8), (8,9), ..., (17,18).

The remaining 11 equations are $\|P_i\|^2-b^2=0$ for $i=8,\ldots,18$. The exact inequalities show that $z\mapsto z-MG(z)$ is a contraction mapping that closed ball of sup-norm radius $10^{-18}$ into itself. The tested $\|I-MDG(x_0)\|_\infty<1$ implies invertibility of $M$, so its unique fixed point is a zero of $G$. A nested refinement gives the displayed bracket. The root certificate verifies feasibility of the full 21-disk configuration, including the origin and the remaining boundary disk; the recorded squared-distance margin for inactive pairs exceeds 0.694.

**3. Local exclusion at the exact root.** For a feasible projected framework $z$ in the local ball, the first 26 components of $G(z)$ are nonnegative, and the last 11 vanish; the contact equalities need not remain active. Let $z_*$ be the exact isolated root and $A=\int_0^1 DG(z_*+t(z-z_*))\,dt$. Then

$$
b(z)-b_*=e_b^T A^{-1}G(z).
$$

The uniform rational inverse-row certificate bounds $\|I-AM\|_\infty<0.000764$, with each of the first 26 entries of $e_b^TM$ greater than 0.003358 and the row-error bound in the $\ell^1$ norm less than 0.000482. Hence the relevant entries of $e_b^TA^{-1}$ are positive. Consequently $b(z)\ge b_*$. Together with the global cover and its original-radius transfer, this excludes every strictly smaller feasible enclosing radius. This is an exact inequality certificate, not a numerical stationarity test.

### Reproduction and review

- [Manuscript (revised PDF, fixed commit)](https://github.com/555tery/quandle-orbit-series/blob/c7ab7390c240902eaa965d2e331dbdb4ca3c7790/circle-packing/Disks-21-22-23-revised.pdf)
- [Detailed N21 proof and original algorithm](https://github.com/555tery/quandle-orbit-series/blob/c7ab7390c240902eaa965d2e331dbdb4ca3c7790/circle-packing/certificates/n21/GLOBAL_EXACT.md)
- [Reproduction instructions](https://github.com/555tery/quandle-orbit-series/blob/c7ab7390c240902eaa965d2e331dbdb4ca3c7790/circle-packing/REPRODUCE.md)
- [N21 public certificate archive (ZIP)](https://github.com/user-attachments/files/35836528/n21_exact_optimum_candidate_issue113.8.zip)
- [Original complete candidate, December 3, 2026 (UTC)](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7391640545) and [consolidated record](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7392001667)

Expected SHA-256 of the archive:
```text
30a545595e13c09f9565f4e122ae95cafa2c0888af27759901f5adfaa6aee290
```

The public archive was downloaded again for this submission audit: 9,268,798 bytes, 110 entries, expected SHA-256 and ZIP CRC checks all matched. Paths and relative data dependencies of the replay scripts were inspected. A fresh exact local check in Python 3.12.16/NumPy 2.3.5 regenerated the published bracket. Separately, a new AI-assisted verifier working directly on the frozen rational JSON recalculated the 37 equations and their Hessians using exact fractions, both contraction certificates, all 184 inactive pair inequalities, containment, and the inverse-row inequality. The computed bound on the row error was 0.0004814976408 and the minimum relevant multiplier was 0.00335803073815. The separately written Hilde `local21.py` and his Burnside enumeration were also rerun successfully from the frozen inputs; the composition count 41,158 was independently recomputed. A separate fresh run of the archived rational lift recertification (`certify_lift.py`, including all 33,153 pair-angle table entries), stored accounting (`audit_global.py`), and angular localization (`angle_localize.py`) also matched the published results, with maximum Cartesian error $2.5953819352017195\times10^{-7}$. All 38,320 to 976 origin-reduction transfers were independently reconstructed and compared element-for-element. These fresh checks cover the local stage, table bounds, enumeration, transfer, and angular enclosure. The heavy exhaustive DFS and radial localization were not rerun in this audit; the earlier published full replay and separately written Hilde check are the evidence for those stages. Preserve the original rational JSON before rerunning local generators, which may write replacement copies. After checking the SHA-256 and extracting into a fresh writable directory, enter its `n21_phase` directory. The published reproduction guide specifies Python 3 with NumPy, Numba, mpmath and SciPy as appropriate; record your exact package versions. Run with assertions enabled and stop on any failure. Do not rely on prebundled outputs after an unsuccessful invocation. Replay commands:

```sh
set -euo pipefail
unset PYTHONOPTIMIZE
export NUMBA_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1
python certify_lift.py
python replay_global_exact.py
(cd upper_cover && python build_tables.py && python replay_cover.py && python localize.py)
python local_exact.py
python refine_root.py
(cd upper_cover && python angle_localize.py)
python audit_global.py
```

The final `audit_global.py` checks shipped bookkeeping and is supplementary, not a replacement for actually running the exclusion and local checks. The outputs should match the published counts (41,158 dihedral classes in all, 976 reduced seeds, 596 localized boxes, zero unprocessed or terminal frontier after final refinement).

For the exact local part alone, [a new read-only standard-library verifier](https://github.com/555tery/quandle-orbit-series/blob/d3e8c6de11d2eef3a0649f9994e7893d8c760f33/circle-packing/certificates/n21/verify_n21_local_frozen.py) checks the frozen ZIP without executing archive modules or recomputing floating-point matrix proposals. Run:

```sh
python3 -B verify_n21_local_frozen.py n21_exact_optimum_candidate_issue113.zip
```

This checks local inequalities and attainment independently of floating-point BLAS, not global coverage.

For an independently implemented checker, the archive includes the following data (paths relative to `n21_phase/`):
- Coarse angular/radial data and coverage: `bounds.npz`, `lift_5.2523174751.json`, `global_coverage.json` and saved `v2_*`, `batch_*`, `v3_*` and `prop_*` results.
- Surviving profile and fine cover: `upper_cover/bounds.npz`, `bounds_fine.npz`, `coarse.npz`, `cover_summary.json`, `terminal_boxes.npz`, `unique_core_boxes.npy`, `localization.json`, `localization.npz`, `angle_localization.json` (the latter files all inside `upper_cover/`).
- Exact algebraic data: `upper_certificate.json` (rational coordinates/contact data), `local_exact_data.json` (rational nominal vector and approximate inverse, radii), `local_exact.json` and `refined_root.json`.

The stored global status arrays and counters are not standalone per-node proof traces: their soundness and complete coverage must be checked by a full search replay or a separately implemented checker. The independent Hilde implementation linked below provides such a comparison. I welcome MinMax Arena's own verifier or review rather than asking the site to trust saved outcomes.

**Independent corroboration.** Brandon Hilde, with Claude assistance, [reports replaying the same SHA-256 archive](https://github.com/555tery/quandle-orbit-series/issues/113#issuecomment-7392870706). His [separate-code recheck](https://github.com/BrandonHilde/arc-chord-bench/tree/1db671ba4a3195f6bc61f97fd306052329e66065/optimality-21) reports independently reproducing the exclusion of five profiles and 4,943 of 4,950 classes of the sixth, with the seven remaining classes localized using a different radial grid and pruning implementation, as well as the exact local root and minimum. It reports approximately 12 minutes on a laptop for its recheck. This is corroboration of the same mathematical argument, not an independent derivation or full Lean verification; it uses two input files from my archive and was written after inspecting the original approach.

**Scope and disclosure.** The proof depends on the published small-order lower bounds and the soundness/completeness of the geometric reductions, interval bounds and replayed cover. The research and manuscript were prepared with AI assistance. Our candidate was publicly posted on December 3, 2026 (UTC). I welcome independent replay and mathematical review by MinMax Arena. I request recognition of the global optimality proof, not attribution of the existing Reis packing or a numerical leaderboard record.

Danil Pokulevskii (GitHub: 555tery)
