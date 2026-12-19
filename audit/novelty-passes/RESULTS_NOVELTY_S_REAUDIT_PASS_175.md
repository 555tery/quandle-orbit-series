# Category S re-audit — pass 175 (2026-12-15)

Continuation of [pass 174](RESULTS_NOVELTY_S_REAUDIT_PASS_174.md). Seven previously unscreened S entries reviewed through their linked proof comments and targeted public searches. Not independent specialist review, exhaustive bibliography or a new exact computational replay. For related results, internal subsumption is a reason for conservative review, not an assertion that earlier historical discoveries lose their priority.

## C-14

**S → C.** The prime-cube proof is coherent: the only nonnormal step is from an order-p subgroup to G, and the switched voltage construction handles p>=5; p=3 uses symmetry. However for odd p all groups of order p^3 have class <=2 and hence lie within the scope of C-273 (conditional on that proof); the p=2 and abelian cases are credited to earlier Kao results. C-44 also extends the exponent-p branch. The row's independent contribution versus the broader class-two program, including the independently recorded G17, requires separation; earlier historical dates are preserved and no priority reversal is inferred. See https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7272955346 and https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7312352942.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## C-44

**S → C.** The voltage switch and the prefix margin estimates are plausible, and the argument is materially stronger than Hamiltonicity alone. But the full class of exponent-p groups with central commutator of order p is contained in the stated class-two scope of C-273 (whose proof also needs further audit); the external G21 class-two work is a close overlap. The proof technique could remain an independent historical contribution, but the statement-level novelty and independence should not be presumed twice. Preserve the earlier date and proof; no claim of invalidity or loss of historical priority. See https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7273194789 and https://github.com/lnv-louis/math/blob/main/programs/gillibert/CLASS_TWO.md.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## C-273

**S → C.** The nonsplit cyclic-kernel construction in log 13 includes a substantive drift adjustment, but the full theorem depends on imported Property (E), signed coset-coordinate machinery, the cyclic base in log 11, and the endpoint-to-graph lifting argument. In particular the final assertion that Property (E) propagates for nonregular actions is compressed into a reference to G21/log 11 and the last-path reversal; this pass did not independently establish it for arbitrary stabilizers or replay the entire external proof. The closest external G21/G25 constructions and their exact exponent restrictions must also be compared. Retain the result as a serious proof candidate, but the full graph-level theorem is not yet sufficiently audited for S. See https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7312352942 and https://github.com/lnv-louis/math/blob/97eb3453f1fa560f7b0115cc7fa921e368734379/programs/gillibert/PRIME_SIXTH_CLASS_TWO.md.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## C-137

**S → C.** The recorded matrix certificate gives the trace obstruction and adds a commutator relation to the primitive-power quotient. However Dlugie (arXiv:2607.13316) already realizes the primitive quotient inside a braid-power quotient and proves infinitude at exponent five. It is unresolved whether the extra commutator fifth power is already forced or satisfied by a previously published braid/Burau quotient. The closest full-text comparison failed in this pass (https://academ.us/article/2607.13316/); the abstract alone does not answer that question. The matrix certificate was read but not independently replayed this pass. Retain the exact strengthened statement and its clear distinction from B(2,5); no assertion that the claim is false or that Dlugie proves the additional relation.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## C-02

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7228812604). For gap one the midpoint norm identity forces a nonzero direction of unit norm, and its endpoint energy difference is at least four, a contradiction. For every gap at least two the construction uses orthogonal paired-coordinate blocks and, for an odd gap, the explicit triple y=(1,1,2), h=(1,1,-1). The residual squared norm is represented in the remaining coordinates by a maximal-square decomposition and Lagrange's theorem. The used-coordinate bound is O_C(sqrt(d)), leaving room uniformly in b. This establishes a genuine converse for complete central shells, distinct from earlier annulus constructions that delete progression vertices (Elsholtz–Pach, https://doi.org/10.1007/s10623-020-00769-0, discuss Elkin's annuli). No exact prior equivalent was found in the limited search. The result does not improve the unrestricted r_3 bound.

## C-11

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/93#issuecomment-7271962150), explicitly recorded as user-supplied. The harmonic lifting and boundary vanishing-order result (Kenig–Zhao, https://arxiv.org/abs/2107.06324) produce a nonzero harmonic leading jet divisible by the tangent coordinate. Hadamard division and vanishing along accumulating open second-boundary patches force divisibility by that coordinate twice, impossible by harmonic Cauchy uniqueness. The global argument uses the accessibility condition and propagation of coincident boundary germs; the exposed point of a common physical convex hull supplies the required tangency. Searches located earlier special-class uniqueness theorems and local stability, including https://www.sciencedirect.com/science/article/pii/S0375960105013770 (strictly convex smooth nonanalytic class) and https://www.aimsciences.org/article/doi/10.3934/ipi.2008.2.301; these abstracts do not imply the stated general contact theorem. Full-text comparison and independent PDE/geometric review remain needed. This is not full single-wave Schiffer uniqueness and the user's attribution is retained.

## C-37

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/98#issuecomment-7273062770). The two explicit lifts of fair path distributions yield respectively q(h-1) and h-1 vertical steps, with uniform expected counts within each class (equal fibres and centrality are essential). The desired mean a(hq-1)/(a+b) lies between those endpoints under the stated inequality and automatic upper bound. Rational interpolation followed by translation averaging gives a fair finite multiset. The high/low constructions work for arbitrary central extensions satisfying these hypotheses, not solely the odd class-two groups of C-273 or a Cartesian product. The earlier Kao Palomar entry https://open-research-index.vercel.app/r/palomar/PALOMAR-2026-11-28-000040 records related fair traversal results, but the retrieved summary does not establish this precise interpolation. No exhaustive comparison of all extension theorems; no optimal necessity claim for the fairness condition itself.

## Inventory

S 92 → 88; C 117 → 121; all other categories and total 1170 numbered IDs unchanged. Across passes 171–175: 34 of the original 104 screened, 16 transferred, 18 provisionally retained, 70 not yet screened in these passes. No new or retired IDs.
