# Category S re-audit — pass 186 (2026-12-15)

Final eight entries of the initial 104-result cohort. Read all eight source comments and foundational facial-walk checkpoint O. Fresh exact matching replays in JavaScript, rational Fourier certificate replay in Python, targeted literature search. No specialist review, exhaustive priority audit or new Lean proof.

## U-20261212-498

**S → C.** Short-walk weights and the splitting/charging proof were reread; no counterexample found. Austin Ulrigg, On the Genus Polynomial of Cubic Graphs (arXiv:2607.25410, July 2026), explicitly uses the short-face/long-face split at twice the girth. Full-text HTML and PDF retrieval failed, leaving the precise theorem comparison already flagged in pass 113 unresolved. The signed marked-corner extension through 2g+1 may be distinct, but retain in C until the prior-work boundary is checked.

## U-20261212-499

**S → C.** The arithmetic charge bound for girths 19–26 was independently reproduced; the higher-girth bound is analytic. The same close Ulrigg preprint and unresolved full-text comparison apply to the underlying short-face framework. The extension to 3g−1 with explicit constants is promising; transfer conservatively pending exact priority comparison. No numerical failure or counterexample found.

Sources: [Ulrigg](https://arxiv.org/abs/2607.25410), [checkpoint O](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7292411437), [498](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7304103077), [499](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7304269555). The same-direction doubled-edge surgery splits incoherent faces. For 498 the resulting short cycles share a single edge; small girths require separate counts. For 499 the disjoint shared edges give R_g and charge bounds. Recomputed maxima for g=19..26: numerators 2600,3136,3248,3840,4224,4352,5040,5760; denominators 4096,4096,8192,8192,16384,16384,32768,32768. This supports the mathematics but not historical priority.

## U-20261212-350

**S → S, provisional.** [Log 13](https://github.com/555tery/quandle-orbit-series/issues/108#issuecomment-7352078873). The sole odd edge has weight one; halved component depths directly factor an interval, and the first missing depth d forces full d-blocks and multiples of d on the opposite side. Distinct distances among d smallest depths imply d<=3. For d=2 the parity sum forces the opposite size squared to be n or n−2, contradicting Taylor's bound for n>9. For d=3 the opposite internal spectrum uses multiples of three; the two root children of depths one and two supply another multiple. Size inequality excludes n>=36; n=27 sizes 11,16 violate divisibility; n=25 sizes 15,10 leave just five multiples of three for the first side, exhausted by four positive depths and the two children's distance. Remaining residue classes must lie under opposite children, yielding another multiple of three. Taylor's condition and external smaller-order exclusions credited, including https://escholarship.org/uc/item/25h1v6sv. No exact one-odd-edge theorem found; no full order-25 exclusion.

## U-20261212-355

**S → S, provisional.** [Log 14](https://github.com/555tery/quandle-orbit-series/issues/108#issuecomment-7400862259). Fourier identity from uniform distance spectrum and common nonnegative coverage measure checked. Python Fraction replay with pi<355/113 verifies three strict moment recursions and completed-square bound 0.1466258019595... > 0.1466, while upper bound 0.1412146017699... < 0.1413. Polynomial maximum bound via stationary points x=(3±sqrt(137))/16 and x=3/4. Therefore delta>0.0155; integer S<=1810 and delta>=47/3000. No matching Fourier overlap bound located in limited search; unrelated LCA relaxation excluded from this claim.

## U-20261212-467

**S → S, provisional.** [Checkpoint N](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7292193321). Private leaf vector gives independent scalar diagonal and cross vector. For alpha=1 scalar elimination shifts B' by zz^T, for alpha=0 nonzero z cross-pair pivot projects V'/<z>. Uniform projected diagonal fibre follows by toggling zz^T to correct the sole diagonal discrepancy. Tree separation survives because the line lies in one side of each cut. Local generation survives projection; if Q not contained in V', choose the private vector in Q. Inverse self-pairing on im B' is linear and gives nonnegative sum over L∩im B', strict at B'=0. Douthitt–Oxley https://arxiv.org/abs/2306.07514 and https://arxiv.org/abs/2405.02099 provide structural prior art, not an identified exact expectation theorem. No arbitrary rank-one-space claim.

## U-20261212-468

**S → S, provisional.** [Checkpoint O](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7292268527). Double-edge balanced parity yields half internal circle on average, odd parity averages two edge signs. Deletion changes face count by at most one; strictness follows from nonbalanced induced signature for nonbridge, exact bridge deletion gain otherwise. Leaf/bridge/degree-two reductions, theta/cycle bases, and partial 2-tree degeneracy exclude a simple cubic K4-minor-free core. Triangle identities yield the stated minimal-counterexample restriction. Local tables reread, not independently re-enumerated this pass. No earlier exact strict fixed-signature theorem located.

## U-20261212-541

**S → S, provisional; fresh exact replay.** [Checkpoint M](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7292120061). Independently implemented 16 closures and four twist sets as flag involutions. All 40320 permutations: random-sign numerator (denominator 64) negative only 32 cases, each −16; 592 zeros; minimum positive 2. Fixed-twist numerator (denominator 16) negative histogram −16:32, −4:128. Checked alternating four-cycle characterization and all-four-endpoint condition for negative cases, zero mismatches. Each exterior boundary cycle belongs to one connected component, giving the structural exclusion. Exterior permutations are not necessarily equiprobable.

## U-20261212-542

**S → S, provisional; fresh exact replay.** [Checkpoint E](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7290852091). Independently constructed corner and edge involutions, extracted internal circles/open matchings for every sign, accumulated signed weights after all spoke flips. All exterior perfect matchings grouped by collapsed port pair multiset; exact minima reproduced.

| k | orbits | denominator | min numerator | max numerator | negative orbits |
|---:|---:|---:|---:|---:|---:|
|2|2|8|2|8|0|
|3|5|32|5|32|0|
|4|17|128|2|128|0|
|5|73|512|8|512|0|
|6|388|2048|-4|2048|6|

Finite-local theorem, not a graph counterexample to the unrestricted conjecture.

## Inventory and completion

S 75 → 73; C 134 → 136. All 16 pass protocols (171–186) were checked by exact ID extraction: 104 distinct IDs, zero duplicates, zero remaining unscreened S entries, 31 transferred. 73 retained (70.2%), 31 transferred (29.8%). Total 1170 numbered IDs unchanged. Completion of the screening cycle is not a proof of correctness or priority of all retained results. Further review should address concrete dependency and priority obligations.
