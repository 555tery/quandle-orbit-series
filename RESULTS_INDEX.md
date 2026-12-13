# Mathematical results index

Snapshot: 2026-12-12 (incremental update; historical audit dated 2026-12-04) · [All public issues](https://github.com/555tery/quandle-orbit-series/issues)

This is the root navigation index of recorded statements, **not** a collection of proofs or an independent certification of correctness or priority. The complete statements are stored in the separate category files below. Each stable ID identifies a result, not a claim of novelty. Follow the linked proof for exact definitions, hypotheses, conventions, dependencies and limitations. "Repository proof" means a proof is recorded in the repository; it does not imply independent expert review. "External proof report" means the external author reports a proof or formal verification; it does not imply a local kernel replay. Earlier literature and direct established consequences are separated from research candidates; the category does not certify originality. Partial theorems do not close the parent question.

**Active index:** 1170 numbered entries (503 historical + 667 selected incremental entries); 13 retired IDs are preserved with complete original statements, proof links and reasons in [RESULTS_SUBSUMPTIONS.md](RESULTS_SUBSUMPTIONS.md). IDs are never reused. The historical audit still tracks all 516 earlier result IDs; the new incremental source ledger is linked below. This is a conservative statement-level implication pass, not a certified minimal independent axiom system.

## Current novelty classification — methodology review 148 (2026-12-14)

Extends the A–E convention of [COLLATZ_RESULTS_INDEX.md](COLLATZ_RESULTS_INDEX.md) with category S (presumed novel). Classification is attached to each full statement ID, not to an issue, proof technique, evidence label, or prefix (e.g. original E-01 is not automatically category E). The 22 previously unnumbered literature entries are also classified, but counted separately so that the stable numbered inventory is 1170. Retired IDs remain in RESULTS_SUBSUMPTIONS.md and are excluded from these totals.

| Category | Numbered IDs | Earlier unnumbered literature entries | Total classified entries | Meaning |
|---|---:|---:|---:|---|
| [A — Earlier result / stronger prior theorem](RESULTS_INDEX_A.md) | 4 | 10 | 14 | Earlier result covers the recorded statement; alternative proof and external evidence qualifications retained. |
| [B — Direct established consequence](RESULTS_INDEX_B.md) | 543 | 12 | 555 | Direct specialization or routine implication, not necessarily earlier verbatim publication. |
| **[S — Presumed novel / no explicit prior match located](RESULTS_INDEX_S.md)** | 49 | 0 | 49 | Substantive research statements whose recorded targeted literature comparison found no earlier explicit equivalent or complete established implication. Provisional, not certified priority. |
| [C — Research result, priority unresolved](RESULTS_INDEX_C.md) | 247 | 0 | 247 | Research content not yet sufficiently compared, mixed statements with substantial unresolved overlap, or externally attributed results without a priority determination. |
| [D — Internal consequence / consolidation](RESULTS_INDEX_D.md) | 275 | 0 | 275 | Internal dependency, intermediate/superseded route, repeated report, or cross-index navigation; not independent discovery or evidence of earlier external publication. |
| [E — Computational, auxiliary or open-proof record](RESULTS_INDEX_E.md) | 52 | 0 | 52 | Finite checks, certificates, proof candidates and formalization checkpoints; proof limitations preserved. |
| **Total** | **1170** | **22** | **1192** | Classified inventory entries, not a count of theorems, original contributions or independent discoveries. |

**12 December intake.** The 28 newly extracted statement IDs U-20261212-01–28 were initially assigned to category C (priority unresolved), following the owner's corrected instruction. Passes 78, 80, 124 and 125 have since reclassified ten of them. Prior-art qualifications remain attached to their statements. Existing historical classifications are unchanged by this transfer. The batch covers selected recent external-problem manuscripts and linked research checkpoints, not every issue comment.

**Policy.** A/B classifications require explicit existing attribution or a complete direct implication at the stated scope; using standard tools (CRT, cohomology, graph theory, Smith form, compactness, etc.) is insufficient by itself. A composite row containing a potentially substantive new deduction remains C unless the entire row has a clear established implication or the audit isolates a substantive unmatched contribution suitable for S. S requires a dated statement-level comparison, a precise description of the unmatched contribution, and no identified earlier equivalent or complete direct implication. Absence of a search hit alone is insufficient. S is a working presumption, not proof of novelty or correctness; known components and external attribution remain credited, and later stronger results do not erase historical priority. S can be downgraded after new evidence. Unsearched rows, substantial unresolved overlaps and material gaps in the closest prior-art comparison remain C. D denotes internal dependency or consolidation, not lack of originality. E is reserved for records whose main contribution is a computation, auxiliary/candidate construction or open-proof checkpoint; an exact constructive or computer-assisted theorem is not automatically E. A paper-level conditional theorem may be C or S when the mathematical statement is substantive, with its hypotheses intact. External proof reports retain their original attribution and do not become repository achievements by inclusion. If uncertain, retain C and require a theorem-by-theorem prior-art audit. Cross-index entries in #116/#118 and the Collatz index must not be added as independent discoveries.

**Scope of review 1.** Editorial classification of the existing full index rows and recorded attributions, including selected explicit dependency explanations. No new literature search, re-proving, certificate replay, or external priority verification was performed. C is a conservative default rather than a positive novelty finding; S is the separate provisional positive classification. Future changes require a dated source, precise statement and complete implication for A/B; a substantive new part of a mixed row should be kept or split under a new ID rather than discarded. Existing evidence labels and proof links are unchanged.

**Principal-result novelty audit, passes 1–146:** [919 distinct detailed comparisons and one revisited C-129 and two screening records](RESULTS_NOVELTY_AUDIT_2026-12-11.md). Nine full statements moved from C to B, 28 C entries were initially retained with comparison notes, and one E retained. Methodology review 4 promotes 14 of those 28 to S using the recorded comparisons; the other 14 remain C. No new literature search or proof verification was performed in review 4. Pass 2 added 24 comparisons and seven C-to-B transfers. Pass 3 assesses eight further IDs: five C→B, one C→S, two retained C (including a proof concern for Q-46). Pass 4 assesses eight further IDs: four C→B, two C→E, two retained C. Pass 5 assesses six fresh C rows (three C→B, one C→S, two retained C, including one screening only) and revises U-20261211-10 E→S after checking its full internal reaudit. Pass 6 assesses six fresh C rows (four C→B, one C→S, one retained C) and revisits U-20261211-20 C→B. Pass 7 assesses eight fresh C rows (seven C→B, one retained C). Pass 8 assesses six fresh C rows (five C→B, one C→D) and revisits G-82 C→S after comparing the full construction with genus and ideal-class literature. Pass 9 assesses seven fresh C rows (one C→S, four C→B, two C→D), including Q-38 on the unrestricted free YBE solution's noninjectivity. Pass 10 assesses seven fresh C rows (five C→B, one C→D, one retained C with scope concern) and revisits Q-46 C→B after resolving the pass-3 objection. Pass 11 assesses five fresh C rows and three revisits: one C→S (Q-21), two C→B, three C→D, two retained C. Pass 12 assesses seven fresh C rows and one revisit: one C→S (Q-40), two C→B, three C→D, two retained C (one screening only); the Q-54 relative commutator objection is resolved. Pass 13 moves six fresh group-theory C rows to B and revisits G-06, retained C pending the finite two-generator lemma audit. Pass 14 assesses six fresh C rows and one revisit: G-08 C→S (exceptional flat two-generator 2-groups and exact width), four C→B, G-60 and G-06 C→D. Pass 15 assesses six fresh C rows and one revisit: G-21 C→S (bounded-exponent counterexample), five C→B, G-54 C→D. Pass 16 moves eight fresh group-theory C rows to B (G-49, G-58, G-59, G-61, G-62, G-64, G-66, G-69). Pass 17 assesses six fresh group-theory C rows: G-72, G-79, G-87, G-88 C→B; G-36 and G-89 C→D. Pass 18 assesses seven fresh braid/crystallographic C rows: B-18 C→A; B-14, B-16, B-19 C→B; B-15, B-24, B-25 C→D. Pass 19 assesses six fresh braid/crystallographic C rows: B-20 C→S; B-08, B-09, B-27 C→B; B-11, B-17 C→D. Pass 20 moves four fresh combinatorics/linear-algebra C rows to B (C-08, C-19, C-42, C-53). Pass 21 moves four fresh C rows to B (C-46, C-52, C-86, C-168) and C-145 to D as an internal correction. Pass 22 moves five fresh C rows to B (C-175, C-183, C-275, C-277, C-278). Pass 23 moves C-02 to S, C-17 and C-39 to B, and C-54 and C-259 to D. Pass 24 moves C-33 to S and C-30, C-45, C-85 and C-89 to B. Pass 25 moves C-28, C-95, C-181 and C-189 to B, and C-141 to E. Pass 26 moves C-94, C-176 and C-187 to B, C-49 to D, and C-149 to E. Pass 27 moves C-91 to S, C-87, C-269 and C-272 to B, and C-114 to D. Pass 28 moves C-274 and C-192 to B, C-76 to D, and C-143 and C-169 to E. Pass 29 moves C-137 to S, C-125, C-127 and C-142 to B, and C-135 to E. Pass 30 moves C-116, C-146, C-151 and C-166 to B, and C-171 to E. Pass 31 moves C-188 and C-206 to B, C-43 and C-215 to D, and C-252 to E. Pass 32 moves C-111, C-123, C-190 and C-205 to B and C-254 to E. Pass 33 moves C-12 and C-37 to S, and C-13, C-15 and C-191 to B. Pass 34 moves C-14 and C-44 to S, and C-50, C-67 and C-68 to B. Pass 35 moves C-47, C-48, C-75, C-88 and C-90 to B. Pass 36 moves C-23, C-78 and C-101 to B and C-284 to E; C-77 remains C after reading its full recovery argument. Pass 37 moves G-120, G-121, G-122, B-01 and B-02 to B, revisiting the earlier B-01/B-02 screenings. Pass 38 moves G-124, G-125, G-129, G-131 and G-132 to B. Pass 39 moves G-126, G-127, C-216, U-20261211-09 and U-20261211-43 to B. Pass 40 moves C-182, C-184, C-185, C-193 and C-207 to B. Pass 41 moves C-186, C-289 and E-05 to B. Pass 42 moves E-06, E-07, E-08, U-20261211-32 and U-20261211-58 to B, retaining external attribution of the three repair results. Pass 43 moves G-133 and C-80 to B by explicit full-scope implications from published hyperbolic-group theorems and elementary prime-gap/residue-line arguments, respectively. Pass 44 moves G-134, C-119, C-195 and C-81 to B by elementary height identities and finite descent, the 1974 HWW pc tables, free-product and affine matching calculations, and near-prime grid/PNT arguments, respectively. Pass 45 moves G-65, C-105 and C-208 to B by explicit elementary or established-theorem deductions, and G-136 to E as an auxiliary formalization checkpoint. Pass 46 moves G-67, G-117, C-113, C-115 and U-20261211-52 to B by explicit counting, commutative-algebra, arithmetic, and compactness deductions. Pass 47 moves G-118, C-120 and C-93 to B by explicit group-theoretic and geometric implications, and C-232 to D as an internal baseline decomposition. Pass 48 moves G-84, C-34 and C-40 to B by explicit bracket calculations and classical local-uniqueness and spectral inequalities. Pass 49 moves G-73, G-115, G-116 and C-92 to B by explicit multilinear, graded-Lie, central-series and torus-transfer deductions. Pass 50 moves U-20261211-48 to S for its arbitrary-monodromy graph-bundle harmonic inequality and C-140 to D as an internal consequence of C-20 and residual theory. Pass 51 moves C-74 and C-79 to B by explicit Fourier and character-sum deductions, and C-249 to D as an internal homological consolidation. Pass 52 moves C-05 and C-06 to D by exact binomial-basis substitution of their internal scalar, homology and central-defect formulas. Pass 53 moves C-07 and C-26 to D as consequences of C-261, and B-13 and C-224 to B by explicit presentation and valuation arguments. Pass 54 moves C-217 to B by Schreier rank and lattice scaling, and C-218 to D by the general contraction theorem and the elementary norm-ideal lemma. Pass 55 promotes G-12 and Q-25 to S after targeted comparisons: the modular brace counterexample and the passive dihedral rigidity family with its quantitative count, respectively, with prior ingredients credited. Pass 56 moves the corrected Q-16, C-280 and U-20261211-45 to B by the subnormal p-core theorem, direct Ramsey embeddings and capacitated b-matching respectively. Pass 57 moves G-75, G-76 and C-210 to B by explicit character-cover, multilinear/Lazard and sofic-cover deductions; the five C-210 swap-count certificates were reproduced. Pass 58 moves U-20261211-57 to B after comparison with earlier affine-state absorption, and U-20261211-60 to D by the resulting affine gluing theorem and dyadic multiplicative orders. Pass 59 moves C-255 to B and C-256 to D by adapted tensor bases and internal support inversion, respectively; exact arithmetic checks on 320 triples passed. Pass 60 moves G-92, G-97 and G-109 to B by central-chief-factor/core arguments, Malcev/Hirsch stabilization and FC/FP2 arguments; the earlier JR and relation-module theorems were visually checked. Pass 61 promotes G-90 and G-113 to S for the finite-rank normal-kernel and dense elementary-amenable criteria, and moves G-110 to B by finite Fourier duality and the internal orbit bound. Pass 62 promotes G-94 to S for the central-power elimination/torsion-free reduction and moves G-93 and G-104 to B by the cyclic Frattini-module estimate and Schur-multiplier/Baire arguments. Pass 63 moves G-96, G-105 and G-106 to B by elementary conjugacy/root arguments, the finite-quotient homology and Baire deduction, and the residual-coinvariant/Prüfer criterion. Pass 64 moves G-101, G-107 and G-112 to B by finite-rank module arguments, Roseblade's theorem with the established orbit bound, and finite-normal-subgroup norm cancellation and duality. Pass 65 moves G-98, G-99 and G-102 to B by the monolithic and finite-abelianization reductions, power-commutator identities, and Malcev/Zassenhaus linear exclusion. Pass 66 moves U-20261211-41 to B by a complete relative Frattini and product-orbit deduction, retaining U-20261211-13 and U-20261211-15 in C after reading their compound proofs. Pass 67 moves G-71 and G-80 to B by integral metabelian Lie spanning, cyclic action-ring ideal generation, graded Jacobi straightening and the existing operator-image lemma. Pass 68 moves C-202, C-270 and C-271 to B by explicit network-flow and Euler estimates, matroid-component splitting, and rational cyclic group-algebra and local-unit arguments. Pass 69 moves C-242 to B by explicit projective incidence counting and integral basis comparison, C-253 to D as a computational-presentation consequence of C-225 and the preceding cycle presentation, and retains C-219 in C. Pass 70 moves C-20, C-131 and C-132 to B by the splitting-automorphism theorem, established prime-exponent maximal-normal invariance, explicit fixed-point lifting and conjugation actions; the HWW sign counts were independently recomputed. Pass 71 moves C-133, C-134 and C-157 to B using Shumyatskii's regular-action centralizer lemma, the classical surface kernel of a triangle group, and the twisted-subgroup/Bruck-loop correspondence; the finite algebra coefficient certificate was recomputed. Pass 72 promotes C-158 to S for the exact central-series and sharp supernilpotence-class theorem, moves C-159 to D as an internal consequence and C-160 to B via the faithful-factor commutator theorem and the reproduced degree-seven certificate. Pass 73 promotes C-11 to S for accessible smooth tangency uniqueness and the physical convex-hull corollary, and moves C-35 to B by explicit current-cutoff and boundary harmonic-jet arguments. Pass 74 moves B-26, C-122, C-154 and C-174 to B by explicit parity-image, paperfolding lag, nilpotent deletion/collection, and Lyndon junction-count deductions. The 893 root count and 37824 cutoff were independently reproduced. Pass 75 moves B-21 and C-41 to B by explicit lattice/relator and Cauchy-reflection/filtered-operator deductions, and B-12 and C-36 to D as internal specialization and consolidation. B-20 and C-11 remain S. Pass 76 moves C-59, C-117, C-118 and C-126 to B by explicit frontier counting, cyclic norm collection, restricted-group and left-3-Engel criteria, and Fricke trace identities with exact arithmetic. The 22 intermediate-prime tests and projective matrix enumeration were reproduced. Pass 77 moves C-152 and C-153 to B by explicit faithful translation, norm and free-object deductions; C-129 remains C after independent replay of the full printed-candidate compression and identification of a relevant unavailable 2011 follow-up. Pass 78 moves U-20261212-01 and -21 to B and -02, -11, -22, -23 to D, by explicit integer stable-image, free-rack fibre and Ramsey inverse-transfer arguments. Pass 79 moves U-20261212-49, -50, -51, -60, -62 and -63 to B by explicit torus lifting, polyhedral LP, Haar-measure ascent and classical binomial/harmonic deductions. Pass 80 moves U-20261212-19, -20, -58, -64, -65 and -66 to B by explicit ring, band, norm-module, classical batched-product and transvection deductions. Pass 81 moves U-20261212-43 through -48 to B by explicit zero-cost contraction, parity correction, partition uncrossing, restricted Hamilton-path block gluing, Kruskal filtration and endpoint-rotation deductions. Pass 82 moves U-20261212-34, -69, -73, -75 to B and -68, -70, -76 to D by exact index, flag, lattice splitting and character-space arguments. U-20261212-78 remains C pending its marked-isomorphism lifting review. Pass 83 moves U-20261212-137, -138, -141 and -150 to B and -142 to D by fibre counting, subgroup index calculus, Möbius–Burnside averaging and central restriction bounds. Pass 84 moves U-20261212-147, -148 and -149 to B and -145, -151 and -152 to D by conjugacy-class homomorphisms, augmented-quandle construction, normal transitivity and affine-defect deductions. Pass 85 moves U-20261212-139 and -156 to B and -131, -135, -136, -155 and -170 to D by Frattini matroid scalars, regular action, colored centralizer, verbal-orbit, marked strata, homology and inclusion-exclusion deductions. Pass 86 moves U-20261212-132, -158, -163 and -174 to B and -175 to D by complement coset reconstruction, Fourier orthogonality, normal-child commutator bounds and metabelian module tower deductions. Pass 87 moves U-20261212-165, -172, -178, -180 and -181 to B and -184 to D by clone recovery, five-term exact sequences, Schreier holonomy, coset mark surgery and matroid optimization. Pass 88 moves U-20261212-187, -188, -189 and -190 to B and -191 and -193 to D by Birkhoff decomposition, permutation cycle bounds, LP circulation and random-bridge compensation. Pass 89 moves U-20261212-185 and -194 to B and -186 and -192 to D by exact divisor-chain optimization, alternating completions and internal threshold/dual estimates; -195 retained C pending strictness verification. Pass 90 moves U-20261212-203 to B and -195, -201, -202 and -204 to D by strict maximum-gain closure, truncated-rank convexity, minimax/greedy separation and pooled opening. This resolves the pass-89 screening of -195. Pass 91 moves U-20261212-206, -208, -209 and -213 to B and -205, -210, -211, -212 and -214 to D by explicit Euler-layer lifts, classical tree-cycle products, regular-factor laws, minimax and internal projection deductions. Pass 92 moves U-20261212-218, -221, -228 and -233 to B and -215, -217, -220, -234 and -235 to D by endpoint-balanced LPs, cut counting, Kruskal threshold counts, weighted Hall deficiency and internal coupling estimates. Pass 93 moves U-20261212-197, -199, -242, -245 and -250 to B and -198, -200, -216, -222 and -224 to D by b-matching and forest inequalities, arc-orbit and matching-interface counts, and internal exact opening and congestion deductions. The previously deferred -200 sharpness check is resolved. Pass 94 moves U-20261212-261, -268, -269, -270, -271, -273, -274 and -275 to B and -276 to D by exact edge counting, interval packing, disjunctive programming, fractional-cover equality, factor/matroid theory and weighted-median optimization. Pass 95 moves U-20261212-267 to S after targeted all-spoke prior-art comparison and an independent 1083-pair arithmetic check; -255, -259, -262, -264 and -283 to B by explicit coordinate, even-walk, alternating-Euler, degree-parity and LP-rounding deductions; -263, -265, -266, -272 and -284 to D as intermediate or combined consequences. Pass 96 moves U-20261212-277, -280, -281, -282, -285, -286, -296, -298, -301, -302 and -303 to B by explicit cycle patching, subset DP, prism construction, matroid greedy, chordal packing, Hall, conditional marginal and orbit-counting deductions; -278 and -279 to D as internal optimization and sufficiency criteria for -277. The -286 counterexample was independently checked over all 77 exchanges. Pass 97 moves U-20261212-300 to S for its exact fairness–traceability equivalence for clique truncations; -290, -291, -292, -294, -295, -304, -305 and -308 to B by explicit alternating-assignment, multiplicity, averaging, cut-state, Tanner, coset and transition-system deductions; -288, -289, -293, -297 and -299 to D as internal consequences or supporting lemmas. -287 remains C for closer leaf-rotation prior-art comparison. Pass 98 moves U-20261212-306 to S for its arbitrary-rank homocyclic lift beyond the explicit G25 boundary; -313, -315, -316, -317, -318, -321, -323, -325, -327 and -329 to B by explicit decomposition, counting, convex separation and group-index deductions; -307, -322, -326 and -328 to D as internal consequences. -309–312 and -314 remain C for closer scope and source review; -324 remains C pending the terminal residual-state convention (M empty). Pass 99 moves U-20261212-319 and -320 to S for two distinct uniform-law lexicographic substitution theorems; -309, -311, -332, -335, -337, -338, -340 to B by explicit cyclic-layer, vector-space, Frattini, parity and voltage deductions; -310, -312, -330, -333, -336, -339, -341, -342 to D as internal consequences. MMM Lemmas 2.4 and 3.6–3.7 and Example 3.9 were checked against PDF text/page images; reliance on the November 2026 preprint is explicit. -314, -324, -331 and -334 remain C. Pass 100 moves U-20261212-343, -344, -346, -348 and -349 to B by explicit cyclic endpoint, orbital component and rooted distance identities; -356 to D as an internal exact fixed-profile search reformulation. Pass 101 moves U-20261212-352, -354, -358, -360, -362, -364 and -365 to B by explicit magnitude, polynomial-ring, tree-path, sumset and matching deductions; -353, -359, -361, -363 and -366 to D as internal refinements. Exact arithmetic for -353 replayed. Pass 102 moves U-20261212-379 to A (Mayer's earlier ring-class rank formula); -370, -372–375, -378, -380–385 to B; -376 to D; -395 to E as a reported finite-field computation pending replay. -371, -377 and -394 remain C, the latter two pending characteristic-two scope corrections. Pass 103 moves U-20261212-386–392 to B by explicit mirror-pair identities, Gram linear algebra, path consistency, signed enumeration and Plotkin counting; -393 to D as a conditional internal concatenation consequence; -396–398 to E as reported finite-field computations pending full replay. Six patterns in -389 and the final 20-residue count in -398 independently checked. Pass 104 moves U-20261212-401–404, -406, -407, -409, -411, -412 and -414 to B by explicit edge-root slack, compact spectral approximation, equality, mass-exchange, moment and zonoid deductions; -405, -408 and -413 to D as internal refinements. Exact Bernstein coefficients for -408 independently replayed. -410 remains C. Pass 105 moves U-20261212-415, -416, -418–420, -422–424 and -426 to B by explicit CRT, cyclotomic, lattice, Gram and geometric deductions; -417, -421, -425 and -427 to D as internal refinements. Pass 106 moves U-20261212-428–430, -436–438, -444–446 and -448–450 to B by explicit line/rank, involution, CRT, McCormick, geometric-series, PNT, symmetric-polynomial, Euclidean-algorithm and transvection deductions. Pass 107 moves U-20261212-431–435, -439–442 and -447 to B by explicit square criteria, residue counting, affine-coset valuation and Newton difference arguments; -443 to D as a McCormick gap-transfer refinement. Pass 108 moves U-20261212-451, -452, -454–456 to B by explicit cyclic difference-constraint elimination, cycle-ratio, separable convex allocation, point-radius path dominance and inverse-row Neumann deductions; -453, -457, -458 to D as internal propagation, conflict-cylinder and midpoint refinements. Pass 109 moves U-20261212-467 and -468 to S (tree-sum diagonal-fiber and strict subcubic fixed-sign comparisons); -459 and -460 to B by matching arithmetic; -466 to D as a consequence of -467; -461 and -462 to E (unestablished rank-seven 3/8 bound and independently replayed algebraic obstruction). -463–465 remain C pending full-text prior-art comparison; finite bouquet base and 4096-matrix enumeration independently replayed. Pass 110 moves U-20261212-477 to S for its sharp componentwise diagonal-rank bound and equality classification; -469, -470, -473, -474, -478 and -479 to B by explicit Fourier, rank, thinning and ribbon-surgery deductions; -472 and -480 to D as internal consequences. -471, -475 and -476 remain C pending closer prior-art/certificate audit; the full finite distinct-type check for -476 was independently reproduced (111888 nonzero-syndrome comparisons in dimension three). Pass 111 moves U-20261212-481, -482, -484–486 and -488 to B by explicit equivariant-action, associated-quandle and standard simple-group arguments; -483 and -487 to D as specializations/combinations of the decorated-orbit criteria. -489 remains C pending comparison with Saki's exact infinite scope. The revised Militaru work reports external results by Saki and Jung; their full DOI texts were inaccessible. Pass 112 moves U-20261212-490, -491, -493 and -495 to B by explicit bordered-rank/character, subdivision and finite matching calculations; -492 to D as an application of -491. -494 remains C pending closer literature comparison of the theta-block shortening theorem. Independently replayed 33570 weighted-rank comparisons through order four and the local theta quotient table. Corrected the common additive constant in the intermediate gluing calculation without changing its final gap. Pass 113 moves U-20261212-496, -497 and -501 to B by rank-one, deleted-product chain-space and ribbon-surgery deductions; -500, -502 and -503 to D as internal compression, nearest-completion and row-lemma consequences. -498 and -499 remain C pending comparison with recent short-face literature (arXiv:2607.25410); all eight arithmetic maxima for -499 independently reproduced. Pass 114 moves U-20261212-549, -551 and -555 to B by explicit Gram/hull, percolation and bordered-rank deductions, and -547 and -550 to D by internal gluing and shortening consequences. No independent finite-certificate replay in this pass. Pass 115 moves U-20261212-566 and -568–573 to B by explicit modular, Haar, binomial, entropy and residue-count deductions, and -567 to D as a composition with the conditional routing input -564. Replayed 36 inverse paths over all odd unit representatives modulo 54 and checked the numerical bounds. Pass 116 moves U-20261212-574, -577, -583 and -584 to B by explicit forced-word, residue, CRT and affine interval deductions, and -562, -563, -575, -579 and -586 to D as internal conditional consequences. Replayed all 18 unit residues for total lengths 12 and 13. No independent external census or gap verification. Pass 117 moves U-20261212-591 to B by the elementary inverse-unit and parity-cylinder construction, and -544, -558, -559, -580, -581, -588 and -589 to D by explicit internal subgroup-marker, census and harmonic-recurrence deductions. The full intrinsic criterion -543 and substantive deck and aggregate-census claims remain C pending comparison. Pass 118 moves U-20261212-595, -596, -597 and -599 to B by explicit graded-ring, augmentation, PI and linear-algebra deductions, and -557, -593, -594 and -598 to D as internal conditional consequences or reformulations. No Burnside finiteness or Collatz convergence proved. Pass 119 moves U-20261212-601 and -605 to B, and -554, -590, -592 and -602 to D. Independently replays -600's exhaustive small subgroup census and -601's rank-four stabilizer; -600 remains C pending external comparison. Pass 120 moves U-20261212-604 to B and -546, -553, -560 to D; retains -543, -545, -600 in C (the last a revisit). Replayed small subgroup census, eight block and nine positive/two negative parabolic certificates, and compared Saki v2, Militaru v4, Conder–Tucker and the earlier simple permutation group regular-set theorem. Later Saki text unavailable. Pass 121 moves U-20261212-538, -539 and -552 to B, and -556 and -587 to D; retains -540 and -548 in C. Independent JavaScript exact enumeration reproduces 21 tangle types' minima and small hyperplane gaps, and checks 250970 binary matrix instances in 4381 ensembles. No resolution of Conjecture 9.6 or unrestricted Q4. Pass 122 moves U-20261212-38, -40, -42 and -606 to B and -39, -41 and -607 to D. These are explicit LP determinant, factor-polytope, Euler-trail and conditional stationary-transfer deductions; no independent external mixing or Fair Traversal conjecture resolution. Pass 123 moves U-20261212-92, -93, -94, -95, -97 and -98 to B and -96 and -99 to D. Exact finite replay checks 21844 affine-branch values, 37872 shell images and 10800 Newton coefficient instances. The results are restricted representation/counting deductions, not an efficient factorization method or unconditional complexity lower bound. No independently efficient factoring invariant established. This is a targeted audit, not a proof review or complete priority determination. Pass 124 assesses five fresh rows: -24 and -526 C→B via the trace rank and central-socle/Burnside deductions, -527 C→D via digit-sum orbit bounds; -03 and -534 remain C (stronger conclusion and full CFSG proof/priority respectively). Pass 125 moves -52, -53, -54, -100 and -101 C→B via Bellman iteration, Bernoulli Fourier analysis, sector diameter, rational tangent and cyclic-group deductions; -28 and -33 C→D as internal finite-test and interval refinements. Pass 126 moves -102, -103, -104, -105, -123 and -124 C→B via monotone product-table, KKT/semialgebraic, circular greedy, convex-cycle and central extension/cohomology deductions; -106, -126 and -127 C→D as direct internal refinements. Pass 127 moves -117 C→A (2017 centralization reflector and direct seed reformulation), -112, -113 and -118 C→B via planar circulation, isotone-cone and subdirect-product deductions, and -115, -125, -128, -129, -157, -160 and -177 C→D as direct internal refinements. Pass 128 moves -168 C→B via central order-p and stabilizer-normalizer arguments (related September 2026 nilpotent-homomorphism preprint noted), -161, -169, -173, -225, -226 and -241 C→D as direct internal refinements; -240 remains C pending comparison of the weighted finite-depth restricted-rotation theorem. Pass 129 moves -324 and -377 C→B via forest rank and discriminant/Frobenius deductions, -247, -248, -249, -252, -257 and -258 C→D as direct internal rotation/filtration refinements; -256 remains C pending priority comparison and -394 remains C pending explicit smooth odd-characteristic scope repair. Pass 130 moves -371 and -513 C→B via Riemann–Hurwitz/Galois counting and bordered rank/dual incidence deductions, -368, -369, -516, -531 and -533 C→D as direct internal refinements; -521 remains C because the finite part is known from Militaru and the arbitrary-index infinite scope has not been fully compared. Pass 131 moves -05 C→B via elementary quaternion and residual-finiteness calculations, -06, -36, -37, -78, -535 and -537 C→D as direct internal constructions/refinements; -536, -541 and -542 remain C pending priority comparison or independent finite certificate replay. Pass 132 moves -82, -109 and -110 C→B via alternating matching/assignment and elementary angular geometry; -31, -79 and -80 C→D as direct internal relative-Frattini and optimal-repair consequences. -107 remains C with a general-N scope warning (M≤N is needed), and -603 remains C pending closest-prior comparison. Pass 133 moves -347 and -357 C→B via elementary tree metrics and coefficient reconstruction, -367 and -532 C→D as direct internal metric and decorated-type refinements; -518, -520 and -528 remain C pending closer prior-art comparison. Pass 134 moves -81, -83, -84, -86 and -91 C→D as direct internal bridge, cycle/duality and factor-polytope refinements; -88, -90 and -111 remain C for closest-prior comparison. Pass 135 moves -61 C→B via Lucas and geometric sums (corrects the log's exact ten-monomial assertion to an upper bound), -57, -59, -85, -87 and -89 C→D as direct internal refinements; -55 and -56 retained C after limited Coxeter/cubic-law literature screening. Pass 136 moves -29, -32, -71, -72, -74 and -77 C→D as direct internal coset, Frattini, central-splitting and deck refinements; -30 remains C after limited orbit-tree literature screening. Pass 137 moves -130, -133, -134, -143 and -144 C→D as direct internal complement-lattice, counting and deck-shift consequences; -140 remains C after preliminary comparison with quandle extension automorphism theory. Pass 138 moves -146, -153, -154, -159 and -171 C→D as direct internal exponent, capacity, tensor-family, deletion and gluing-index deductions; -162 and -166 remain C for closest-prior comparison. Pass 139 moves -207, -238 and -514 C→B via Euler transition-slot colouring, convex mixtures of fair path laws, and binary congruence/rank comparison. The source's order-at-least-two hypothesis is restored in -207. Pass 140 moves U-20261212-227 and -237 C→B via elementary block-transitive cyclic lifting and weighted endpoint rotations; -229, -239, -253, -254 and U-20261211-49 C→D as direct internal filtration, centered deletion, coprime-port and capacity consequences. The nonconstant optimizing dual hypothesis is restored in U-20261211-49. Pass 141 moves U-20261212-223, -230, -231, -232 and -236 C→D as direct internal near-face, small-quotient, endpoint-repair and Hall-budget applications. U-20261212-219 remains C after rechecking the nontransitive bundle construction and limited literature screening. Pass 142 moves U-20261212-244 and -246 C→B via direct endpoint rotations and matching/half-degree counting, -243 and -251 C→D as internal local-action and forbidden-union applications, and retains -287 C after analytical review and targeted literature screening. Pass 143 moves U-20261212-334 and -345 C→B via the published cyclic-layer lemma and adaptive square-splicing argument; -512 C→D as a direct quantitative row-monotonicity application; -260 remains C after checking its specific one-visit obstruction. Pass 144 moves U-20261212-506, -517, -524 and -525 C→D as direct internal chromatic, planar dual and rack-marker applications; -529 remains C after exact rational replay of the finite sharpness certificate. Pass 145 moves U-20261212-565 C→B via the published Matveev bound, and -576 and -585 C→D as direct internal routing/census applications; -564 and -582 remain C pending verification of modified external proof inputs. Pass 146 moves U-20261212-331 C→B via three direct cycle-automorphism, Cartesian-quotient and endpoint-displacement counterexamples; the paper-step attribution relies on the earlier recorded PDF reading.

## Working with the split index

- Load this root file for the category definitions, inventory counts and navigation. Load only the relevant category file for full statements and evidence.
- For a novelty audit, start with [category C](RESULTS_INDEX_C.md) and fetch only the relevant thematic section or line range when possible. Use [category S](RESULTS_INDEX_S.md) for publication candidates. Consult other category files or the audit ledger only when needed.
- Every numbered statement has exactly one canonical row, in its current category file. The category is independent of the ID prefix. Earlier unnumbered literature entries are kept in A or B and counted separately. The scope summary in S is navigation, not extra inventory.
- When changing a category, move the entire original row to its destination file, preserve its stable ID, statement, evidence and source links, append the comparison in the audit ledger, and update the counts in this root file and both affected category files. Do not copy full statements into the root index or duplicate rows across categories.
- Category files preserve the original thematic grouping and order within each section. Historical research logs and links are retained; the [pre-split snapshot](https://github.com/555tery/quandle-orbit-series/blob/9d1a0541e523098d6835c38ec0a6dae092d8b52c/RESULTS_INDEX.md) is immutable. The migration itself changes no novelty classification or proof status.

## Contents

- [Category S — Presumed novel / no explicit prior match located](RESULTS_INDEX_S.md)
- [Category A — Earlier result / stronger prior theorem](RESULTS_INDEX_A.md)
- [Category B — Direct established consequence](RESULTS_INDEX_B.md)
- [Category C — Research result, priority unresolved](RESULTS_INDEX_C.md)
- [Category D — Internal consequence / consolidation](RESULTS_INDEX_D.md)
- [Category E — Computational, auxiliary or open-proof record](RESULTS_INDEX_E.md)
- [Principal-result novelty audit — passes 1–99](RESULTS_NOVELTY_AUDIT_2026-12-11.md)
- [Incremental source ledger (440 comments)](RESULTS_INCREMENT_2026-12-11.md)
- Third statement extraction — 2026-12-12 — 28 IDs: [B (6)](RESULTS_INDEX_B.md#third-statement-extraction--2026-12-12), [C (16)](RESULTS_INDEX_C.md#third-statement-extraction--2026-12-12), [D (6)](RESULTS_INDEX_D.md#third-statement-extraction--2026-12-12)
- [External-problem index and proof files](POTENTIALLY_SOLVED_INDEX.md)
- [Detailed Collatz results index](COLLATZ_RESULTS_INDEX.md)
- [Historical audit ledger and comment links](RESULTS_AUDIT.md)
- [Subsumed results and dependency explanations](RESULTS_SUBSUMPTIONS.md)

## S — Presumed novel results

[Open category S, including the scope summaries and full statements](RESULTS_INDEX_S.md).

## Topic navigation

For compatibility with earlier section links, each topic below points to the category files that contain its entries. Numbers are current entry counts for this migration snapshot.

## Quandles, racks and free biquandles

[S (7)](RESULTS_INDEX_S.md#quandles-racks-and-free-biquandles) · [B (15)](RESULTS_INDEX_B.md#quandles-racks-and-free-biquandles) · [C (12)](RESULTS_INDEX_C.md#quandles-racks-and-free-biquandles) · [D (10)](RESULTS_INDEX_D.md#quandles-racks-and-free-biquandles) · [E (5)](RESULTS_INDEX_E.md#quandles-racks-and-free-biquandles)

## Groups, braces and operator series

[S (11)](RESULTS_INDEX_S.md#groups-braces-and-operator-series) · [B (78)](RESULTS_INDEX_B.md#groups-braces-and-operator-series) · [C (25)](RESULTS_INDEX_C.md#groups-braces-and-operator-series) · [D (8)](RESULTS_INDEX_D.md#groups-braces-and-operator-series) · [E (4)](RESULTS_INDEX_E.md#groups-braces-and-operator-series)

## Braid groups and representations

[S (3)](RESULTS_INDEX_S.md#braid-groups-and-representations) · [A (1)](RESULTS_INDEX_A.md#braid-groups-and-representations) · [B (12)](RESULTS_INDEX_B.md#braid-groups-and-representations) · [C (4)](RESULTS_INDEX_C.md#braid-groups-and-representations) · [D (6)](RESULTS_INDEX_D.md#braid-groups-and-representations)

## Combinatorics, Burnside groups, graphs and analysis

[S (13)](RESULTS_INDEX_S.md#combinatorics-burnside-groups-graphs-and-analysis) · [B (110)](RESULTS_INDEX_B.md#combinatorics-burnside-groups-graphs-and-analysis) · [C (94)](RESULTS_INDEX_C.md#combinatorics-burnside-groups-graphs-and-analysis) · [D (32)](RESULTS_INDEX_D.md#combinatorics-burnside-groups-graphs-and-analysis) · [E (31)](RESULTS_INDEX_E.md#combinatorics-burnside-groups-graphs-and-analysis)

## External applications and acknowledgements

[B (4)](RESULTS_INDEX_B.md#external-applications-and-acknowledgements) · [C (2)](RESULTS_INDEX_C.md#external-applications-and-acknowledgements) · [D (1)](RESULTS_INDEX_D.md#external-applications-and-acknowledgements) · [E (1)](RESULTS_INDEX_E.md#external-applications-and-acknowledgements)

## Known earlier — numbered results (A/B)

[A (1)](RESULTS_INDEX_A.md#known-earlier--numbered-results-ab) · [B (19)](RESULTS_INDEX_B.md#known-earlier--numbered-results-ab)

## Results from earlier literature

[A (10)](RESULTS_INDEX_A.md#results-from-earlier-literature) · [B (12)](RESULTS_INDEX_B.md#results-from-earlier-literature)

## Incremental mathematical results — 2026-12-11

[S (4)](RESULTS_INDEX_S.md#incremental-mathematical-results--2026-12-11) · [B (10)](RESULTS_INDEX_B.md#incremental-mathematical-results--2026-12-11) · [C (7)](RESULTS_INDEX_C.md#incremental-mathematical-results--2026-12-11) · [D (4)](RESULTS_INDEX_D.md#incremental-mathematical-results--2026-12-11) · [E (4)](RESULTS_INDEX_E.md#incremental-mathematical-results--2026-12-11)

32 selected statement-level entries since the December 4 baseline. New IDs U-20261211-xx are permanent and do not replace old IDs. See the [complete incremental source navigation ledger](RESULTS_INCREMENT_2026-12-11.md) for all 440 newly created or updated comments across 17 returned threads; this selection is **not** an exhaustive theorem-by-theorem extraction of those comments. The dedicated [Collatz index](COLLATZ_RESULTS_INDEX.md) now covers #116 through ordinal 196 (432 statement IDs including #118); #119 is separately indexed below. Evidence labels record reported proofs or checks, not independent mathematical validation. No historical novelty count is asserted.

## Second statement extraction — 2026-12-11

[S (3)](RESULTS_INDEX_S.md#second-statement-extraction--2026-12-11) · [B (12)](RESULTS_INDEX_B.md#second-statement-extraction--2026-12-11) · [C (8)](RESULTS_INDEX_C.md#second-statement-extraction--2026-12-11) · [D (1)](RESULTS_INDEX_D.md#second-statement-extraction--2026-12-11) · [E (1)](RESULTS_INDEX_E.md#second-statement-extraction--2026-12-11)

28 additional selected statements; all prior IDs retained. This pass emphasizes structural results that can be transferred across problems. No separate independent proof or priority audit. For #119, all nine AR logs now have statement-level links (AR-009 is U-20261211-32). For #116, the dedicated [Collatz index](COLLATZ_RESULTS_INDEX.md) now includes 432 entries and covers comments through ordinal 196; do not sum overlapping general and Collatz entries as independent discoveries.

## Third statement extraction — 2026-12-12

[B (6)](RESULTS_INDEX_B.md#third-statement-extraction--2026-12-12) · [C (16)](RESULTS_INDEX_C.md#third-statement-extraction--2026-12-12) · [D (6)](RESULTS_INDEX_D.md#third-statement-extraction--2026-12-12) · [External problem overview](POTENTIALLY_SOLVED_INDEX.md)

Permanent IDs U-20261212-01 through U-20261212-28. New mathematical statements from the recent Carvalho, Bou-Rabee–Hooper, Jespers/Lebed, Van Name, Khodkar–Landman/Maran and Zelmanov files and associated issue checkpoints. The original classification of existing results is unchanged; no independent proof or priority verification in this extraction. Computational diagnostics accompany the relevant statements instead of being counted as new theorems.

## Fourth statement extraction — 2026-12-12

[B (16)](RESULTS_INDEX_B.md#fourth-statement-extraction--2026-12-12) · [C (2)](RESULTS_INDEX_C.md#fourth-statement-extraction--2026-12-12) · [D (8)](RESULTS_INDEX_D.md#fourth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-29–U-20261212-54. Selected statement extraction from #117 (orbit-tree reconstruction and nonrecognition), #98 (Fair Traversal), #78 (torus potentials and progression-free sets), #113 (circle-packing sector geometry). Source links and limitations retained. This is not exhaustive thread coverage. All new entries assigned to category C pending novelty audit.

## Fifth statement extraction — 2026-12-12

[B (8)](RESULTS_INDEX_B.md#fifth-statement-extraction--2026-12-12) · [C (2)](RESULTS_INDEX_C.md#fifth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#fifth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-55–U-20261212-66. Five statements from #79 (group-algebra quotients, spectral projectors, cubic and quartic rank criteria) and seven from #115 (binomial/harmonic factoring reductions and symplectic quandle coverings). All are initially C pending statement-level classification, including explicitly elementary records. No new proof or experiment, no assertion of historical priority, and no solution of either parent problem. Prior rows are unchanged.

## Sixth statement extraction — 2026-12-12

[B (3)](RESULTS_INDEX_B.md#sixth-statement-extraction--2026-12-12) · [C (1)](RESULTS_INDEX_C.md#sixth-statement-extraction--2026-12-12) · [D (8)](RESULTS_INDEX_D.md#sixth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-67–U-20261212-78. Twelve selected statements from #117 logs 63–69: rank-one affine matrix families, central and noncentral marked stabilizer optimization, finite splitting indices, rank-two equal-index nonrecognition, central annihilation, deck rigidity and last-layer kernel counting. All initially C pending statement-level classification; no new proof, experiment or priority verification and no full conjecture solution. Earlier rows unchanged.

## Seventh statement extraction — 2026-12-12

[B (1)](RESULTS_INDEX_B.md#seventh-statement-extraction--2026-12-12) · [C (2)](RESULTS_INDEX_C.md#seventh-statement-extraction--2026-12-12) · [D (10)](RESULTS_INDEX_D.md#seventh-statement-extraction--2026-12-12)

Permanent IDs U-20261212-79–U-20261212-91. Thirteen selected statements from #98 logs 45, 50–54 and 56: balanced repair and exchange laws, shortest-chain and extremal-factor obstructions, dual scale and absorption, endpoint potentials and orbit-polytope redundancy. All initially C pending statement-level classification; no new proof, experiment, priority verification, or full Fair Traversal solution. Earlier rows unchanged.

## Eighth statement extraction — 2026-12-12

[C (0)](RESULTS_INDEX_C.md#eighth-statement-extraction--2026-12-12) · [B (9)](RESULTS_INDEX_B.md#eighth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#eighth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-92–U-20261212-102. Eleven selected statements from #115: joint lattice counts, modular hyperbola polynomial branches, affine representation lower bounds, modular shells, Newton precision and caching, weighted tangent strips, scalar-power probabilities, and prime-table aggregates. All initially C pending statement-level classification, including explicitly classical consequences. No new proof, experiment, priority verification, or improved general factoring algorithm. Earlier rows unchanged.

## Ninth statement extraction — 2026-12-12

[B (7)](RESULTS_INDEX_B.md#ninth-statement-extraction--2026-12-12) · [C (4)](RESULTS_INDEX_C.md#ninth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#ninth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-103–U-20261212-115. Thirteen selected statements from #113: finite stationary-radius candidates, exact angular phase tests, convex conflict regions, conditioned integer cuts, wall promotion, blocker optimization, facial stress cones, and radial rank/interval-cover bounds. All initially C pending statement-level classification. Later reported Lean milestones are linked as context, not counted as new theorems or a complete optimum certificate. No new proof, experiment, or priority verification. Earlier rows unchanged.

## Tenth statement extraction — 2026-12-12

[C (5)](RESULTS_INDEX_C.md#tenth-statement-extraction--2026-12-12) · [B (3)](RESULTS_INDEX_B.md#tenth-statement-extraction--2026-12-12) · [D (5)](RESULTS_INDEX_D.md#tenth-statement-extraction--2026-12-12) · [A (1)](RESULTS_INDEX_A.md#tenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-116–U-20261212-129. Fourteen selected statements from #117 logs 54–57 and 60–62: covering and marked-group reflectors, independent pair capacity, deletion descent, full-support degree twists, cohomological image, exact local word/source orders and global gluing defect. All initially C pending statement-level classification; no new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Eleventh statement extraction — 2026-12-12

[B (5)](RESULTS_INDEX_B.md#eleventh-statement-extraction--2026-12-12) · [C (1)](RESULTS_INDEX_C.md#eleventh-statement-extraction--2026-12-12) · [D (9)](RESULTS_INDEX_D.md#eleventh-statement-extraction--2026-12-12)

Permanent IDs U-20261212-130–U-20261212-144. Fifteen selected statements from #117 logs 28–29, 34–35 and 38–40: complementary peripheral data, exact counting and base ambiguity, marked and cyclic frames, simultaneous replacement ranks, Frattini matroid dependence, last-layer translation quotients, joint incidence counts and deck rigidity. All initially C pending statement-level classification, with external attributions and limitations preserved. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twelfth statement extraction — 2026-12-12

[B (6)](RESULTS_INDEX_B.md#twelfth-statement-extraction--2026-12-12) · [D (8)](RESULTS_INDEX_D.md#twelfth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-145–U-20261212-158. Fourteen selected statements from #117 logs 16–19 and 21–22: complement restrictions, branch-image and affine forcing, bounded helper coalitions, affine-defect capacity, counterexamples to auxiliary equality/order targets, and spectral deformation histograms. All initially C pending statement-level classification, preserving classical and external attributions. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Thirteenth statement extraction — 2026-12-12

[B (4)](RESULTS_INDEX_B.md#thirteenth-statement-extraction--2026-12-12) · [C (4)](RESULTS_INDEX_C.md#thirteenth-statement-extraction--2026-12-12) · [D (6)](RESULTS_INDEX_D.md#thirteenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-159–U-20261212-172. Fourteen selected statements from #117: exact deletion, Frattini and row-relation separation, triangular central factors, two-root class bounds and compression, elementary resolution, visibility arrangement, overlap defect, and cohomological descent. All initially C pending statement-level classification, preserving external attributions. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Fourteenth statement extraction — 2026-12-12

[C (10)](RESULTS_INDEX_C.md#fourteenth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#fourteenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-173–U-20261212-184. Twelve selected statements from #117 logs 3, 5, 7–14: cyclic carry relation lattices, metabelian norm filtrations, pointed counts and Smith bounds, Schreier flags, central-direction transfer, noncentral mark surgery and matroid optimization, pair-visible separation and simultaneous cover rank extrema. All initially C pending statement-level classification, preserving classical attributions and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Fifteenth statement extraction — 2026-12-12

[C (12)](RESULTS_INDEX_C.md#fifteenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-185–U-20261212-196. Twelve selected statements from #98 logs 41–44 and 48: sharp threshold reserve, uniform covers and paired exchanges, color-transfer obstruction, random-bridge surgery, strict optimum gap, dual closing inequalities, mixed-cover compensation and maximum-tier completion constraints. All initially C pending statement-level classification, preserving classical attributions and limitations. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Sixteenth statement extraction — 2026-12-12

[C (8)](RESULTS_INDEX_C.md#sixteenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-197–U-20261212-204. Eight selected additional statements from #98 logs 57–59: continuous and integer graded profiles, sharp parity threshold, invariant forest cuts, explicit arbitrary-law opening obstruction, canonical rank-defect contraction, ordered-price minimax certificates, exact pooled opening, and separation of fixed-grade and orbit-color obstructions. All initially C pending statement-level classification; earlier classifications retained. No new proof, experiment, priority verification, or unrestricted conjecture solution.

## Seventeenth statement extraction — 2026-12-12

[C (10)](RESULTS_INDEX_C.md#seventeenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-205–U-20261212-214. Ten selected additional statements from #98 logs 60–62: exact pooled forest and multigraph lifts, transition-slot colouring, double-tree and coincident-endpoint criteria, uniform regular-factor laws, weighted projection loss, stable projection dominant, nonnegative congestion and conditional tree-spine bounds. All initially C pending statement-level classification, preserving classical inputs and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Eighteenth statement extraction — 2026-12-12

[C (10)](RESULTS_INDEX_C.md#eighteenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-215–U-20261212-224. Ten selected additional statements from #98 logs 63–65: exact uniform walk realization, defect contraction, endpoint polyhedron and balanced duality, general harmonic bundle composition, endpoint repair and separator bounds, zero-cost and near-boundary exclusions, and capacity-only face certificates. All initially C pending statement-level classification, preserving classical inputs and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Nineteenth statement extraction — 2026-12-12

[C (10)](RESULTS_INDEX_C.md#nineteenth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#nineteenth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-225–U-20261212-236. Twelve selected additional statements from #98 logs 66–69: arbitrary-capacity quotient exclusions, cyclic cheapest-port lifting, Kruskal excess and exact profile gluing, small quotient extension to q≤9, weighted port repair and directed pricing, exact Hall defect, integer chain budget, spectral transport bounds and minimal-counterexample constraints. All initially C pending statement-level classification, retaining classical inputs and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twentieth statement extraction — 2026-12-12

[C (9)](RESULTS_INDEX_C.md#twentieth-statement-extraction--2026-12-12) · [D (3)](RESULTS_INDEX_D.md#twentieth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-237–U-20261212-248. Twelve selected additional statements from #98 logs 33–36: weighted port rotations, opposite-half fair laws, centered-dual cyclic/cubic/quartic exclusions, cross-cell transfer, regular quotient obstruction, majority/balanced port labels, half-degree and kernel-free endpoint avoidance. All initially C pending statement-level classification, retaining classical inputs and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-first statement extraction — 2026-12-12

[C (11)](RESULTS_INDEX_C.md#twenty-first-statement-extraction--2026-12-12) · [D (4)](RESULTS_INDEX_D.md#twenty-first-statement-extraction--2026-12-12)

Permanent IDs U-20261212-249–U-20261212-263. Fifteen selected additional statements from #98 logs 37–40: forbidden-union expansion, minority and majority ports, simultaneous deletion and coordinate rank, clipped endpoint filtration and one-step refinement, alternating reachability, explicit one-visit obstruction, exact multivisit budget, and balanced-Euler port-graph construction. All initially C pending statement-level classification, retaining classical inputs and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-second statement extraction — 2026-12-12

[C (13)](RESULTS_INDEX_C.md#twenty-second-statement-extraction--2026-12-12)

Permanent IDs U-20261212-264–U-20261212-276. Thirteen selected additional statements from #98 logs 22–25: odd-cycle defect matching, exact generalized Petersen all-spoke criterion and lattice obstruction, interval-reversal profile hull and support, multi-seed LP, fractional linear arboricity, super-edge-connectivity, uniform simple factors, inner box and weighted-median repair margin. All initially C pending statement-level classification, preserving classical inputs and external credit. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-third statement extraction — 2026-12-12

[C (14)](RESULTS_INDEX_C.md#twenty-third-statement-extraction--2026-12-12)

Permanent IDs U-20261212-277–U-20261212-290. Fourteen selected additional statements from #98 logs 26–30: tree-and-spine repair, fixed-tree weighted DP and robust Hall conditions, one-cut optimization, signed loss and graphic rank penalty, uniform subcubic-tree law and margin, subtree repair packing, strict exchange obstruction, weighted leaf rotation and spectral bounds, simultaneous closure and rooted degree augmentation. All initially C pending statement-level classification, preserving classical inputs and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-fourth statement extraction — 2026-12-12

[C (15)](RESULTS_INDEX_C.md#twenty-fourth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-291–U-20261212-305. Fifteen selected additional statements from #98 logs 17–21: representation spectral criterion, full-port deletion, finite boundary states, deficient-port matching and spectral lifting, clique truncation and three-port detachment, interface matching and cell bounds, local turn criterion, unbounded raw interfaces and forbidden-transition reduction. All initially C pending statement-level classification, preserving classical inputs and proof dependencies. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-fifth statement extraction — 2026-12-12

[C (17)](RESULTS_INDEX_C.md#twenty-fifth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-306–U-20261212-322. Seventeen selected additional statements from #98 logs 11–12 and 14–16: arbitrary-rank homocyclic defects, coset profile hulls, regular subgroup scope, orbital-color cyclic lifts, elementary abelian cycle hulls, non-Cayley family, robust and dense primitive criteria, short forests, lexicographic closure, Eulerian blow-up projection and module-prime reduction. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-sixth statement extraction — 2026-12-12

[C (17)](RESULTS_INDEX_C.md#twenty-sixth-statement-extraction--2026-12-12) · [B (1)](RESULTS_INDEX_B.md#twenty-sixth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-323–U-20261212-340. Eighteen selected additional statements from #98 logs 31–32 (six) and #103 logs 3–6 (twelve): exact search bounds and column generation, Boolean block obstruction, bipartite weighted endpoints, coprime ports, Nakanishi proof-step counterexamples, Frattini and folded lifts, strong-edge quotient, thin covers, joint zero-voltage lifts and Hamilton-space obstruction. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-seventh statement extraction — 2026-12-12

[B (8)](RESULTS_INDEX_B.md#twenty-seventh-statement-extraction--2026-12-12) · [C (4)](RESULTS_INDEX_C.md#twenty-seventh-statement-extraction--2026-12-12) · [D (4)](RESULTS_INDEX_D.md#twenty-seventh-statement-extraction--2026-12-12)

Permanent IDs U-20261212-341–U-20261212-356. Sixteen statements from #103 logs 7–8 (six) and #108 logs 11–14 (ten): square-capacity and adaptive splicing, cyclic endpoint sums, odd-order Boolean rank, invariant-cycle obstruction, diameter-centered Leech profiles, rooted polynomial and signed moments, odd-edge restrictions, magnitude and truncated-ring rank, radial overlap and exact LCA reconstruction. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-eighth statement extraction — 2026-12-12

[B (6)](RESULTS_INDEX_B.md#twenty-eighth-statement-extraction--2026-12-12) · [D (7)](RESULTS_INDEX_D.md#twenty-eighth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-357–U-20261212-369. Thirteen additional exact search statements from #108 logs 1, 3, 5–7 and 15–16: inverse gluing, forced-edge joins, hereditary domain contraction, triple geometry, exact-cover propagation, compressed shift masks, edge and path packing, terminal support, forced core-shell recursion, incremental refinement and radius/Hall filters. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Twenty-ninth statement extraction — 2026-12-12

[C (14)](RESULTS_INDEX_C.md#twenty-ninth-statement-extraction--2026-12-12) · [B (2)](RESULTS_INDEX_B.md#twenty-ninth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-370–U-20261212-385. Sixteen additional analytical statements from #107: sparse certificates, squareclass obstruction, reciprocal and complementary Jacobian doubling, cubic-field discriminant gluing, oriented Artin characters, local ramification cancellation, conductor support codes, genus/ramification bounds and exact Mestre interpolation obstructions. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, priority verification, rank-ten certificate or unrestricted conjecture solution. Earlier rows unchanged.

## Thirtieth statement extraction — 2026-12-12

[C (15)](RESULTS_INDEX_C.md#thirtieth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-386–U-20261212-400. Fifteen additional statements from #112 (eight) and #107 (seven): DNA geometry, Gram rank, orientation CSP, mask projection and defect counting/stabilization; paired Frobenius criteria, four computer-assisted local restrictions, explicit quadric norm-cube interpolation and cubic defect removal. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, independent replay, priority verification, rank-ten certificate or unrestricted conjecture solution. Earlier rows unchanged.

## Thirty-first statement extraction — 2026-12-12

[C (14)](RESULTS_INDEX_C.md#thirty-first-statement-extraction--2026-12-12)

Permanent IDs U-20261212-401–U-20261212-414. Fourteen exact statements from #114: coupled degree/codegree slack, spectral compression and rigidity, finite weighted approximation, extremal trace, exact template solver, cubic/quartic tail, Bernstein thresholds, moment body and polynomial-size sampling, Hankel constraints, degree-Krylov and mixed moment cuts. C-289 retained as historical summary. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, independent replay, priority verification, or unrestricted conjecture solution. Earlier rows unchanged.

## Thirty-second statement extraction — 2026-12-12

[B (12)](RESULTS_INDEX_B.md#thirty-second-statement-extraction--2026-12-12) · [D (4)](RESULTS_INDEX_D.md#thirty-second-statement-extraction--2026-12-12)

Permanent IDs U-20261212-415–U-20261212-430. Sixteen additional structural statements from the early #115 logs: square-map and zero-divisor invariants, sparse cyclotomic obstruction, shifted unitary-Cayley cycle lattice and Smith form, critical group and log determinant, convex cap and coupled cuts, prefix and suffix geometry, nested McCormick certificates, prime line layers and staircase jumps, modular sum residues. All initially C pending statement-level classification, preserving classical inputs and explicit external credit. No new proof, experiment, independent replay, priority verification, or improved factoring complexity. Earlier rows unchanged.

## Thirty-third statement extraction — 2026-12-12

[B (12)](RESULTS_INDEX_B.md#thirty-third-statement-extraction--2026-12-12)

Permanent IDs U-20261212-431–U-20261212-442. Twelve selected additional statements from #115: odd and dyadic prime-power residue trees and limiting densities, joint polygon counting, reusable modular templates, exactness threshold, polynomial representation, sharp contained-affine-coset barrier, Newton strip bounds, modular residual shells and optimal truncation precision. All initially C pending statement-level classification; classical inputs and explicit limitations preserved. No new proof, independent replay, priority verification, or improved factoring complexity. Category C navigation counts reconciled against actual rows.

## Thirty-fourth statement extraction — 2026-12-12

[B (7)](RESULTS_INDEX_B.md#thirty-fourth-statement-extraction--2026-12-12) · [D (1)](RESULTS_INDEX_D.md#thirty-fourth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-443–U-20261212-450. Eight additional selected #115 statements: normalized gap transfer, lagged common-factor recurrence, unrestricted moment recursion, local polynomial-gcd degree obstruction, restricted nilpotent and materialization barriers, full symplectic orbit decomposition, universal rational monodromy and cyclic Lucas reduction. Earlier U-20261212-60–66 and -99–102 not duplicated; purely empirical benchmarks omitted. All initially C pending statement-level classification, preserving known inputs and limitations. No new proof, independent replay, priority verification, or improved factoring complexity.

## Thirty-fifth statement extraction — 2026-12-12

[B (5)](RESULTS_INDEX_B.md#thirty-fifth-statement-extraction--2026-12-12) · [D (3)](RESULTS_INDEX_D.md#thirty-fifth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-451–U-20261212-458. Eight selected analytical statements from #113: exact fixed-core count criterion and cycle-ratio capacity, triple graph updates, heterogeneous sector budget, point-radius sparsification, inverse-row certificate, conflict-cylinder union and midpoint neighborhood expansion. Existing candidate global optima and stronger numerical radial cuts are not repeated. All initially C pending statement-level classification, preserving classical inputs and explicit limitations. No new proof, independent replay, priority verification, or global packing optimum asserted.

## Thirty-sixth statement extraction — 2026-12-12

[S (2)](RESULTS_INDEX_S.md#thirty-sixth-statement-extraction--2026-12-12) · [B (2)](RESULTS_INDEX_B.md#thirty-sixth-statement-extraction--2026-12-12) · [C (3)](RESULTS_INDEX_C.md#thirty-sixth-statement-extraction--2026-12-12) · [D (1)](RESULTS_INDEX_D.md#thirty-sixth-statement-extraction--2026-12-12) · [E (2)](RESULTS_INDEX_E.md#thirty-sixth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-459–U-20261212-468. Ten selected #102 statements: triangle and two-edge-cut gluing, quantitative cycle-rank-seven theorem, alternating-space counterexample, averaged and fixed-sign star comparisons, cactus theorem, chordal Laplacian boundary comparison, affine diagonal-coset theorem for tree sums, and strict subcubic series-parallel theorem. All initially C pending statement-level classification, preserving classical inputs and proof limitations. No new proof, independent replay, priority verification, or unrestricted Conjecture 9.6 solution asserted. The #79 non-virtual-solvability follow-up is already indexed as U-20261212-03; the #78 step-66 numerical bound is already indexed as U-20261211-23 and not repeated.

## Thirty-seventh statement extraction — 2026-12-12

[S (1)](RESULTS_INDEX_S.md#thirty-seventh-statement-extraction--2026-12-12) · [B (6)](RESULTS_INDEX_B.md#thirty-seventh-statement-extraction--2026-12-12) · [C (3)](RESULTS_INDEX_C.md#thirty-seventh-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#thirty-seventh-statement-extraction--2026-12-12)

Permanent IDs U-20261212-469–U-20261212-480. Twelve selected #102 statements: quadratic Fourier reduction, rank-zero/two positivity, all-rank generating polynomials and sign bounds, complementary diagonals and cut rank, disjoint-cycle radical thinning, binary matroid corank-four and mixed contraction dimension-three theorems, sharp component rank bound, primal deletion/percolation, dual Euler-genus identity, and fixed-sign two-loop majorants. All initially C pending statement-level classification, preserving known inputs and restrictions. No new proof, independent replay, priority verification, or unrestricted Conjecture 9.6 solution asserted.

## Thirty-eighth statement extraction — 2026-12-12

[B (5)](RESULTS_INDEX_B.md#thirty-eighth-statement-extraction--2026-12-12) · [D (1)](RESULTS_INDEX_D.md#thirty-eighth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-481–U-20261212-486. Six selected statements from #123–126: finite decorated-orbit decision procedure, exact inner-group automorphism extension, simple-group regular-subset criterion, abelian outer-group realization, associated-quandle centralizer, and fixed-point-free rack realization. All initially C pending statement-level classification; existing inputs and the external Saki/Jung resolutions are distinguished from repository arguments. No independent proof replay, priority verification, or general infinite Q4 solution asserted.

## Thirty-ninth statement extraction — 2026-12-12

[B (5)](RESULTS_INDEX_B.md#thirty-ninth-statement-extraction--2026-12-12) · [C (2)](RESULTS_INDEX_C.md#thirty-ninth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#thirty-ninth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-487–U-20261212-495. Nine selected statements: three new rack/quandle automorphism follow-ups (exact subgroup recognition, PSL realization, infinite-order kink realization), and six #102 results (zero-centred row monotonicity, weighted rank comparison, almost-dominating duals, subdivision monotonicity, theta-block radical shortening, fixed-sign small-cut gluing). All initially C pending statement-level classification, preserving standard inputs, external attribution and exact limitations. No new proof, independent replay, priority verification, or unrestricted solution asserted.

## Fortieth statement extraction — 2026-12-12

[B (3)](RESULTS_INDEX_B.md#fortieth-statement-extraction--2026-12-12) · [C (2)](RESULTS_INDEX_C.md#fortieth-statement-extraction--2026-12-12) · [D (3)](RESULTS_INDEX_D.md#fortieth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-496–U-20261212-503. Eight selected #102 statements: rank-one signature-class comparison, deleted-product identification, marked-corner short-length comparison, quantitative high-girth short-face dominance, exact dual-bond probabilities, signature distance and nearest completions, reverse Voronoi incidence/mass transport, and circuit transfer with triangle clearing. All initially C pending statement-level classification, preserving classical inputs and limitations. No new proof, independent replay, priority verification, or unrestricted Conjecture 9.6 solution asserted.

## Forty-first statement extraction — 2026-12-12

[C (8)](RESULTS_INDEX_C.md#forty-first-statement-extraction--2026-12-12)

Permanent IDs U-20261212-504–U-20261212-511. Eight selected #102 statements: face-boundary sectors, chromatic derivative expansion, local theta compensation, two-color compression, conditional low-degree parity transitions, articulation gluing/deletion, bouquet thinning with quantitative articulation closure, and tree-cotree percolation with cactus-support containment. All initially C pending statement-level classification, preserving classical inputs and limitations. No new proof, independent replay, priority verification, or unrestricted Conjecture 9.6 solution asserted.

## Forty-second statement extraction — 2026-12-12

[B (1)](RESULTS_INDEX_B.md#forty-second-statement-extraction--2026-12-12) · [C (6)](RESULTS_INDEX_C.md#forty-second-statement-extraction--2026-12-12) · [D (1)](RESULTS_INDEX_D.md#forty-second-statement-extraction--2026-12-12)

Permanent IDs U-20261212-512–U-20261212-519. Eight selected #102 statements: quantitative row separation, simultaneous-sign dual-cycle rank formula, cut-generated alternating-noise compression, fixed-sign component domination, biased loop-model identity, dual local-connectivity criteria, independent-set rank bound, and universal small-p radical-shortening estimate. All initially C pending statement-level classification, preserving classical inputs and earlier dependencies. No new proof, independent replay, priority verification, or unrestricted Conjecture 9.6 solution asserted.

## Forty-third statement extraction — 2026-12-12

[C (6)](RESULTS_INDEX_C.md#forty-third-statement-extraction--2026-12-12)

Permanent IDs U-20261212-520–U-20261212-525. Six selected statements from #123, #125 and #126: finite semisimple product closure, arbitrary cyclic direct products, passive parabolic graph elimination, unitary simple-group realizations in specified ranks, characteristic coset-orbit rack realization, and fixed-label order-marker realization. All initially C pending statement-level classification, preserving standard inputs, external attribution and exact limitations. No new proof, independent replay, priority verification, or unrestricted Q1/Q3/Q4 resolution asserted.

## Forty-fourth statement extraction — 2026-12-12

[B (1)](RESULTS_INDEX_B.md#forty-fourth-statement-extraction--2026-12-12) · [C (3)](RESULTS_INDEX_C.md#forty-fourth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#forty-fourth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-526–U-20261212-531. Six selected statements: three #117 results (exact-kernel stratified marked Burnside formula, local cardinality-vector digit bound, independent edge gluing), and three #102 results (sharp abstract three-terminal loss, nonbranching hypergraph chromatic realization, complete rank-two face-support sector). Earlier stronger two-root and split-base theorems not duplicated. All initially C pending statement-level classification, preserving classical inputs and exact limitations. No new proof, independent replay, priority verification, or unrestricted conjecture solution asserted.

## Forty-fifth statement extraction — 2026-12-12

[C (2)](RESULTS_INDEX_C.md#forty-fifth-statement-extraction--2026-12-12) · [D (4)](RESULTS_INDEX_D.md#forty-fifth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-532–U-20261212-537. Six selected statements: centerless normal-weight-one recognition criterion and directly indecomposable product closure (#123); full-scope CFSG proof candidate with explicit audit conditions and Jung attribution (#125); characteristic kink, singleton-fibre recycling and refined prime-signature cardinality criteria (#126). All initially C pending statement-level classification, preserving standard inputs, external attribution and exact limitations. No new proof, independent replay, priority verification, or unrestricted Q4 solution asserted.

## Forty-sixth statement extraction — 2026-12-12

[C (3)](RESULTS_INDEX_C.md#forty-sixth-statement-extraction--2026-12-12) · [B (2)](RESULTS_INDEX_B.md#forty-sixth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-538–U-20261212-542. Five selected #102 statements: simultaneous-radical feasibility and color-space formula, universal characteristic-vector evaluation at −2, quantitative incomplete alternating-noise criterion, two-edge exterior-connectivity comparison, and sharp finite-local cycle parity certificate. All initially C pending statement-level classification, preserving earlier dependencies, finite-certificate status and limitations. No new proof, independent replay, priority verification, or unrestricted conjecture solution asserted.

## Forty-seventh statement extraction — 2026-12-12

[C (2)](RESULTS_INDEX_C.md#forty-seventh-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#forty-seventh-statement-extraction--2026-12-12)

Permanent IDs U-20261212-543–U-20261212-546. Four selected statements: full intrinsic decorated-subgroup criterion and Aut=Inn realization, centerless regular-subset specialization, full-group kink transfer and four-exception center reduction, and second characteristic marker family for exceptional centers. All initially C pending statement-level classification, preserving dependencies and external attribution. The C-137 virtual-nonsolvability result is already U-20261212-03. No new proof, independent replay, priority verification, or unrestricted Q4 solution asserted.

## Forty-eighth statement extraction — 2026-12-12

[C (1)](RESULTS_INDEX_C.md#forty-eighth-statement-extraction--2026-12-12) · [B (3)](RESULTS_INDEX_B.md#forty-eighth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#forty-eighth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-547–U-20261212-552. Six selected #102 statements: one-sided three-terminal residual gluing, small-tangle exact certificates, shortened-code deficiency and weight-spectrum criterion, odd series-extension monotonicity, planar component/bicycle decomposition and exact coherent-walk weights with splitting surgery. All initially C pending statement-level classification, preserving classical inputs and limitations. No new proof, independent replay, priority verification, or unrestricted Conjecture 9.6 solution asserted.

## Forty-ninth statement extraction — 2026-12-12

[B (1)](RESULTS_INDEX_B.md#forty-ninth-statement-extraction--2026-12-12) · [D (5)](RESULTS_INDEX_D.md#forty-ninth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-553–U-20261212-558. Six selected statements: decomposable and unique full-deck center elimination (#126), fixed-signature perturbation and theta-charging shortening (#102), and favorable antichain census and moving-layer exact-clock extraction (#122). All initially C pending statement-level classification. The Banthia-derived statements retain their external inputs and are not counted as independent discoveries of the external census; no independent proof replay, priority verification, unrestricted Q4 or Collatz solution asserted.

## Fiftieth statement extraction — 2026-12-12

[C (3)](RESULTS_INDEX_C.md#fiftieth-statement-extraction--2026-12-12) · [D (4)](RESULTS_INDEX_D.md#fiftieth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-559–U-20261212-565. Seven selected statements: relative characteristic marker/normalizer tower and central-shift fusion marker (#126), harmonic-normalized aggregate census, linear moving-layer count, harmonic packing, flexible-clock routing, and logarithmic-form separation (#122). All initially C pending statement-level classification; earlier conditional and external inputs credited. No independent proof replay, priority verification, unrestricted Q4 resolution or Collatz proof asserted.

## Fifty-first statement extraction — 2026-12-12

[B (7)](RESULTS_INDEX_B.md#fifty-first-statement-extraction--2026-12-12) · [D (1)](RESULTS_INDEX_D.md#fifty-first-statement-extraction--2026-12-12)

Permanent IDs U-20261212-566–U-20261212-573. Eight selected #122 statements: explicit inverse branching and thin-cluster amplification, Haar transfer and critical-mass obstruction, quantitative near-critical dictionary barriers and spatial scarcity, central binary-bridge estimate, explicit nonproduct discrepancy and fixed-clock spatial transfer. Earlier Banthia/Weaver inputs credited; no independent proof replay, priority verification, real-space net or Collatz proof asserted.

## Fifty-second statement extraction — 2026-12-12

[C (2)](RESULTS_INDEX_C.md#fifty-second-statement-extraction--2026-12-12) · [B (2)](RESULTS_INDEX_B.md#fifty-second-statement-extraction--2026-12-12) · [D (4)](RESULTS_INDEX_D.md#fifty-second-statement-extraction--2026-12-12)

Permanent IDs U-20261212-574–U-20261212-581. Eight selected #122 statements: multiplicative exact-count rare-cylinder bound, quantified partial-admissibility obstruction, actual legal-prefix continuation, sharp length-13 universal inverse block, log-power CRT localization and subsequential variant, quantitative aggregate threshold/layer extension, and growing-depth favorable antichain census. Prior joint support, integer-fibre gap, routing/census and Diophantine inputs credited. No independent proof replay, priority verification, mesoscopic net or Collatz proof asserted.

## Fifty-third statement extraction — 2026-12-12

[C (2)](RESULTS_INDEX_C.md#fifty-third-statement-extraction--2026-12-12) · [B (2)](RESULTS_INDEX_B.md#fifty-third-statement-extraction--2026-12-12) · [D (1)](RESULTS_INDEX_D.md#fifty-third-statement-extraction--2026-12-12)

Permanent IDs U-20261212-582–U-20261212-586. Five selected #122 statements: central-clock integer census, localized and CRT-conditioned weighted census, large-seed affine lattice obstruction, pinned-offset moving-seed census, and elementary nested first-crossing unit cutsets. Earlier weaker moving-layer counts not duplicated; external Row B/Lau inputs credited. No independent proof replay, priority verification, mesoscopic net or Collatz proof asserted.

## Fifty-fourth statement extraction — 2026-12-12

[B (1)](RESULTS_INDEX_B.md#fifty-fourth-statement-extraction--2026-12-12) · [D (6)](RESULTS_INDEX_D.md#fifty-fourth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-587–U-20261212-593. Seven selected statements: odd-fibre parity markers, finite quotient exclusion, prime-to-p label exclusions and complement displacement/splitting (#126); synchronizing parity pattern, logarithmically many favorable cutsets and height-separated favorable cutsets (#122). Earlier dependencies and external census inputs retained. No independent proof replay, priority verification, unrestricted Q4 solution, mesoscopic net or Collatz proof asserted.

## Fifty-fifth statement extraction — 2026-12-12

[B (4)](RESULTS_INDEX_B.md#fifty-fifth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#fifty-fifth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-594–U-20261212-599. Six selected statements: cubic norm-one rigidity, cyclotomic transfer obstruction, cyclic fixed-part generation, finite cubic polarization and fixed-algebra radical criterion (#79); derived-kernel character separator (#117). Classical inputs and limitations retained; no independent proof replay, priority verification, Burnside finiteness or unrestricted height-three recognition theorem asserted.

## Fifty-sixth statement extraction — 2026-12-12

[B (4)](RESULTS_INDEX_B.md#fifty-sixth-statement-extraction--2026-12-12) · [C (2)](RESULTS_INDEX_C.md#fifty-sixth-statement-extraction--2026-12-12) · [D (2)](RESULTS_INDEX_D.md#fifty-sixth-statement-extraction--2026-12-12)

Permanent IDs U-20261212-600–U-20261212-607. Eight selected statements: small residual linear subgroups, rank-four transvection bound, identity-mark replacement, unbalanced kernel-orbit coding and simultaneous regular subsets (#126); a.e. stationary positivity/finite-level retention, harmonic cutset lemma and uniform positive harmonic mass on separated favorable layers (#122). External estimates and finite certificate limitations retained. No independent proof replay, priority verification, unrestricted Q4 solution or Collatz proof asserted.

## External formalization resources

- [AxiomMath/LeanEval-solutions](https://github.com/AxiomMath/LeanEval-solutions) — Lean 4 formalizations of published results, including Nikolov–Segal (uniform and relative commutator width, strong completeness), Ore, Schreier, finite 5-transitive groups, profinite rigidity, Weil and Faltings. Research leads: [#1](https://github.com/555tery/quandle-orbit-series/issues/1), [#9](https://github.com/555tery/quandle-orbit-series/issues/9), [#10](https://github.com/555tery/quandle-orbit-series/issues/10), [#34](https://github.com/555tery/quandle-orbit-series/issues/34), [#38](https://github.com/555tery/quandle-orbit-series/issues/38), [#53](https://github.com/555tery/quandle-orbit-series/issues/53), [#54](https://github.com/555tery/quandle-orbit-series/issues/54), [#75](https://github.com/555tery/quandle-orbit-series/issues/75), [#79](https://github.com/555tery/quandle-orbit-series/issues/79). In particular, see [Nikolov–Segal finite inputs](https://github.com/AxiomMath/LeanEval-solutions/blob/main/cfsg/LeanEval/NikolovSegal/Defs.lean) and [relative commutator lemmas](https://github.com/AxiomMath/LeanEval-solutions/tree/main/cfsg/LeanEval/NikolovSegal/Inputs/RelComm).
- Related: [AxiomMath/CFSG-applications](https://github.com/AxiomMath/CFSG-applications) — formalized results on nonsoluble length, fixed-point subgroups, finite simple sections, ranks and other structural tools.

External reference material only; applicability to individual open problems must be checked against exact hypotheses. No local kernel replay, new solution, or dependency adoption is asserted.

## Issue coverage and research-log navigation

The [historical coverage ledger (2026-12-04)](RESULTS_AUDIT.md#current-issue-coverage-2026-12-04) lists all 111 visible issues (77 open, 34 closed) and accounts for all 947 issue comments in this snapshot. GitHub state is distinct from mathematical status. The 20 new rows select source-linked results and checkpoints; not every comment is a separate result.

Recent threads without a new standalone result row:
- [#109](https://github.com/555tery/quandle-orbit-series/issues/109) — finite Steiner-system target; divisibility and Kramer–Mesner symmetry reduction are standard, not a new design.
- [#110](https://github.com/555tery/quandle-orbit-series/issues/110) — characteristic-zero rank 47 for 4×4 matrix multiplication; rank 47 in characteristic two is not a solution.
- [#111](https://github.com/555tery/quandle-orbit-series/issues/111) — finite Heesch number at least 7; neither a new valid tile nor finite Heesch number has been established in the thread.

See [RESULTS_AUDIT.md](RESULTS_AUDIT.md) for the historical full-text review ledger, candidate registers and research-log pointers. This index contains active statements and direct sources only; proof texts and administrative audit details are kept outside it. Retired IDs referenced by older research logs resolve in [RESULTS_SUBSUMPTIONS.md](RESULTS_SUBSUMPTIONS.md).
