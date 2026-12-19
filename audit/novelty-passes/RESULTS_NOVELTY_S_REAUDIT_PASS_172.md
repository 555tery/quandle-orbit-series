# Category S re-audit — pass 172 (2026-12-15)

Continuation of [pass 171](RESULTS_NOVELTY_S_REAUDIT_PASS_171.md). Seven previously unreviewed S entries checked against linked arguments, internal dependencies and targeted prior-art search. This is an internal screening, not independent peer review or exhaustive literature verification.

## Q-25

**S → C.** The proof is valid for the stated seed and dihedral action. The construction is a one-sided strong twisted union: the passive cycle set acts trivially on the seed and the prescribed permutations define an action by the seed structure relations. Gateva-Ivanova–Majid already treat such extensions and automorphisms (https://arxiv.org/abs/0705.1894; https://arxiv.org/abs/math/0507394). Once the passive set is characteristic and the seed rigid, the centralizer and wreath-product formulas follow from ordinary permutation group theory. The earlier Tsang result already gives unbounded rigidity. Whether the particular seed quotient onto the infinite dihedral group and the quantitative partition lower bound constitute an independently substantive new result requires a sharper comparison.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## G-05

**S → C.** Direct multiplication in the rational matrix model checks the claimed subgroup and strict descending intersection. However the proof explicitly adapts Example 2 of Goncalves–Nasybullov (https://doi.org/10.1080/00927872.2018.1498873), and the same negative answer is also obtained from the authors' finite metacyclic examples via a reduced product in https://github.com/555tery/quandle-orbit-series/issues/8#issuecomment-7133019566. Nicotera (2024), https://doi.org/10.1007/s00013-024-02025-6, supplies related infinite nonnilpotent examples under stronger automorphism hypotheses, but this does not by itself prove the specific intersection assertion. The distinctive rational strict-chain adaptation is insufficiently separated from established mechanisms; no full priority conclusion.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## G-83

**S → C.** The construction's associative algebra, ideal-image verification and dimension counting were reread and the asymptotic coefficient checks. However the entire lower bound is already the lower-bound half of G-10, whose proof explicitly cites this very construction and gives a matching asymptotic for the regular-affine metabelian Lazard subclass, with the same fixed p>k and the stronger general weight-four bound. Thus it should not count as an independent S contribution. The owner's conservative S-to-C rule is applied; eventual D consolidation is plausible but not performed.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## G-10

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/10#issuecomment-7158769675). The restricted upper-bound argument removes the commutator annihilator, applies Macaulay growth to the quotient of the associated graded commutative algebra, then pairs multilinear products with common factors to bound width. The matching lower construction yields the claimed coefficient. The general quadratic lower bound is separate; only the leading restricted asymptotic and its dependence on G-83 were examined in this pass. The full quadratic construction and closest literature deserve a further targeted review.

## G-21

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/8#issuecomment-7184625423). In the trivial extension ring A⋉M over F2, each radical element squares to zero; hence the affine group has exponent four. Finite sets generate finite subrings because the ring is commutative with square-zero radical generators. The persistent e_empty is obtained by applying t_1...t_(n-1) to e_{1,...,n-1}. This is a distinct bounded-exponent strengthening of G-05. Nicotera's 2024 nonnilpotent examples do not establish this exact intersection and exponent claim. No earlier full implication located in targeted search.

## C-33

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271331508). Rechecked the explicit fractional dual: ordinary and shifted horizontal windows sum to one on the last k-j columns; on the first j columns the neighboring weights plus the vertical 1/k give one; tail columns also have total one. Constant fractional primal x_v=1/k gives equality. The k-hole transversal uses successive columns max(j-r,1), so gaps are <=k and all j long vertical lines are hit. Generic fractional matching literature (e.g. https://doi.org/10.1016/j.ejc.2013.11.006) does not establish this specific two-step construction. No earlier exact equivalent identified; general LP duality alone does not supply the witness.

## C-91

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7219019733). The base-four anchored triple construction has affine binary digit maps, injective parameterization and no carries in the integer identity. The delta function has full Boolean degree and Walsh support; composing and multiplying gives the stated degree and sparsity bounds, with support estimates yielding supersaturation. The linear-code maximum follows by intersecting C with the left shift of C∩{top bit=0}, and the alternating-bit example attains the bound. Elsholtz–Pach (https://doi.org/10.1007/s10623-020-00769-0) treat progression-free sets in Z_m^n, not this binary representation of integer progressions; no exact equivalent located. Classical degree, uncertainty and linear-dimension arguments remain credited.

## Inventory

S 100 → 97; C 109 → 112; all other categories and the total 1170 numbered IDs unchanged. Cumulative distinct S entries screened in passes 171–172: 12 of the original 104; 7 transferred, 5 retained provisionally, 92 not yet screened in these passes. No new or retired IDs. No independent proof certification or full literature search; earlier results kept in C whenever substantive doubts arose. G-10's quadratic component remains a future focused review.
