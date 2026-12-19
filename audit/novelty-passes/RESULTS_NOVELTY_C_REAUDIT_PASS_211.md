# Category C re-audit — methodology review 211

17 December 2026 · [Current index](../../RESULTS_INDEX.md) · [Prior review 173](RESULTS_NOVELTY_S_REAUDIT_PASS_173.md) · Baseline commit 15cb43dbb5b9191cc138da4bd973fd365b0507dd.

Scope: four braid-representation records, including two source-level implication checks. No independent proof certification or claim of exhaustive literature coverage.

## B-07

**C → B.** Source: [Bardakov et al., arXiv:2010.03162v1, 7 October 2020](https://arxiv.org/abs/2010.03162), Proposition 1(2), Theorem 3 and Problem 2 (printed pp. 4, 12–13; page images inspected). [Repository proof audit](https://github.com/555tery/quandle-orbit-series/issues/44#issuecomment-7184733227).

The pure group presentation has one generator for each unordered pair and exponent-balanced relators, hence its abelianization is free of rank binom(n,2). Theorem 3 maps sigma_i and rho_i to matrices with the same permutation on the e/g indices, but only rho_i permutes f indices. Thus the two projections of an element in the kernel must be trivial, so the element lies in FVP_n intersect FH_n. On FVP_n the generator rho_i sigma_i^-1 has a shear supported on the two off-diagonal entries (i,i+1) and (i+1,i), of opposite signs, and fixes the g and e permutation indices. Conjugation by the rho permutations transports this shear to each unordered pair. The f permutation is a separate block and commutes with the e/g shear, so the shear restriction is an additive homomorphism on FVP_n. These skew basis matrices are independent over Z, hence its kernel on FVP_n is FVP_n'. Conversely an element of FVP_n' intersect FH_n has trivial shear and both permutations, so Delta is the identity. This is a complete routine implication of the published ingredients, although the preprint explicitly poses the kernel computation as Problem 2. B, not A: no earlier verbatim answer is established. Journal final text not inspected; no extension to another Delta is implied.

## B-04

**C → D.** [Original proof](https://github.com/555tery/quandle-orbit-series/issues/30#issuecomment-7161501864) dated 25 November 2026 and [B-23 local-support obstruction](https://github.com/555tery/quandle-orbit-series/issues/29#issuecomment-7160954518). The earlier review 173 identified the same dependency. Write T=UY where U acts on the first two free generators and Y conjugates these generators simultaneously by the fixed extra generator. Y commutes with U and S=Psi(sigma_1), giving T^-1 S T=U^-1 S U. Thus R=Psi(t) is local even in the full free group. Let p=x_1 x_2, P=p x_3. The two commutators act as conjugation by the same u=p R(p)^-1 on the first three and first two generators respectively; both fix u, and commute. The double commutator is killed. Nontriviality in the subgroup B_3 * <tau_1> is the same reduced alternating-word argument: t=tau_1^-1 sigma_1 tau_1 and the intervening braid syllables have nonzero exponent sums 6, 2 or -4 up to sign. This is the B-23 mechanism after the elementary cancellation, not a second independent general obstruction. The separate answer to the published Problem 5.6 remains credited and the full source row preserved; D is not a historical priority or validity judgment.

## B-20

**C retained.** Review 200 documents the root-of-unity obstruction to the unrestricted sharp equality. The generic parameter construction and universal containment are distinct; a corrected quantifier statement and its proof are needed before reassignment. No claim that the generic theorem is refuted.

## B-28

**C retained.** The indexed row combines a proved O(n^4) generating-symbol estimate with a later O(n^20) relator-count candidate. The former does not entail the latter. Neither automatic promotion to S nor demotion of the entire mixed record to E is justified; separate the candidate if a later statement-level split is approved.

## Inventory

S 65, A 4, B 594, C 142, D 312, E 53 = 1170 numbered IDs; 22 unnumbered literature records unchanged. All four IDs, exact original statements, evidence labels and proof links retained; two transfers only. The C braid navigation count also corrects the pre-existing discrepancy (3 displayed, 4 actual before this review).
