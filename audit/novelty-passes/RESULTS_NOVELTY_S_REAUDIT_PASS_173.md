# Category S re-audit — pass 173 (2026-12-15)

Continuation of [pass 172](RESULTS_NOVELTY_S_REAUDIT_PASS_172.md). Eight previously unreviewed S entries screened against linked proofs and internal dependencies; targeted external searches retrieved the original papers and related representations, not an exhaustive literature review. No independent referee or new computational certificate.

## B-04

**S → C.** The kernel-word calculation in https://github.com/555tery/quandle-orbit-series/issues/30#issuecomment-7161501864 survives. However, writing the extra-generator automorphism as UY with simultaneous conjugation Y commuting with local U and the Artin generator S gives T^-1 S T = U^-1 S U. This reduces the actual image calculation exactly to the universal local-support double-commutator obstruction B-23. Nontriviality follows by the same free-product normal form with t replaced by tau_1^-1 sigma_1 tau_1. It answers a distinct published question (Bardakov et al., DOI 10.1515/jgth-2021-0114), but independence as an S-level contribution is doubtful; further assess whether the reduction merits its own result or consolidation in D.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## B-07

**S → C.** The full kernel computation is mathematically plausible but very close to a direct abelianization consequence of the source's published pure-group presentation and its explicit matrix representation. The two diagonal permutation blocks force membership in FVP_n intersection FH_n; on the pure subgroup the independent skew shears identify the free abelianization, so the residual kernel is precisely the intersection with FVP_n prime. See Chuzhinov et al., https://arxiv.org/abs/2010.03162 and https://github.com/555tery/quandle-orbit-series/issues/44#issuecomment-7184733227. The derivation is useful as an answer to the question but its substantive novelty needs separation from these source ingredients. Journal final text not rechecked.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## Q-28

**S → C.** The exact 3^r filtration and depth appear plausible from the recorded NTT normal-form calculation, but the indexed row also asserts the locally finite product example. The linked source audit (https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7131949393) explicitly leaves the uniform NTT bounds for the local-finiteness corollary incompletely checked. Local finiteness of factors alone does not imply local finiteness of an unrestricted product. In addition the main unbounded-depth conclusion overlaps Q-02 and the exact filtration must be separated from the known NTT construction. See https://purehost.bath.ac.uk/ws/files/195251579/L3EngelExample.pdf and BCNW, DOI 10.1016/j.jalgebra.2020.09.026. No claim that the corollary is false; require a uniform bound on finitely generated subgroups and closer prior-art comparison.

Original statement, evidence and proof links retained in [C index](../../RESULTS_INDEX_C.md).

## B-03

**S → S, provisional.** [Rank-two proof](https://github.com/555tery/quandle-orbit-series/issues/29#issuecomment-7160962131). The parity kernel has Schreier rank three; conjugators p, w, S(w) have linearly independent abelianizations in the normal closure of p for k>0 or k<=-2, since the nonzero support indices of w and S(w) lie on opposite sides of zero. Nielsen–Schreier and Hopficity establish faithfulness. At 0 and -1 the explicit relations give nonfaithfulness. The n>=3 part is shared with B-23; only the rank-two classification is credited as the unmatched scope. No exact earlier classification located in the retrieved related braid literature. The source's nonzero parameter condition remains explicit.

## B-23

**S → S, provisional.** [Universal local-support proof](https://github.com/555tery/quandle-orbit-series/issues/29#issuecomment-7161134826). For a local automorphism T, the Artin full twist on three generators and the square on two generators give the same commutator conjugating word u=pT(p)^-1; one conjugates all three generators, the other only the first two. They commute since the latter fixes u. The double commutator is nontrivial by the standard parabolic B_3 * Z and its reduced normal form. The original paper's nonfaithfulness for a particular one-parameter representation does not establish the universal local-support statement. The exceptional parameter retraction is routine and not separately credited.

## B-20

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/28#issuecomment-7160500508). The prescribed classical restriction forces the commuting pure lattice to act diagonally via the simultaneous edge eigenspaces when t²!=1. Each stabilizer-invariant character annihilates antisymmetric zero-divergence vectors, and the two-indeterminate diagonal representation gives the sharp common kernel. This is more than a particular invalid matrix relation in the source (DOI 10.1515/jgth-2021-0114). The higher-degree faithful model is not the distinct novelty claim; only the universal same-degree obstruction is retained. No matching prior result retrieved.

## B-06

**S → S, provisional.** [Image and simplified kernel proof](https://github.com/555tery/quandle-orbit-series/issues/43#issuecomment-7184732697), [full presentation argument](https://github.com/555tery/quandle-orbit-series/issues/43#issuecomment-7161813755). Independent x and y permutations follow from the short explicit word; paired coordinate translations D_in(y_a) generate the kernel of the sum of abelianizations, including the remaining last-coordinate commutator subgroup via mixed-coordinate commutators. The finite presentation of this coabelian subgroup is prior work (Ascari et al., arXiv:2406.19860); the unmatched part is the exact nonlinear image and pullback to the braid-group kernel. Did not independently replay the substitution or compare the final journal version, DOI 10.1142/S0218216523500931; no independent priority determination.

## Q-10

**S → S, provisional.** [Proof](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7184606635). The elementary matrix argument gives exponents b_(r+1)=b_r+c_r, c_(r+1)=2b_r+c_r and d_(r+1)=2b_r by the conjugate matrix entry bounds and reverse monomial partitioning. The rank-one parametrization has uniquely determined parameters, so the exact cardinality follows by counting ideal coefficients; the least threshold d_r=2P_r determines the singleton depth. The proof is a quantitative refinement of Q-02, not a second independent answer to BCNW Q5.25. The NTT mechanism is credited, and the exact Pell filtration remains the unmatched scope. No new computation was run; comparison with all related matrix constructions remains open.

## Inventory

S 97 → 94; C 112 → 115; all other categories and total 1170 numbered IDs unchanged. Across passes 171–173: 20 of the original 104 screened, 10 transferred, 10 provisionally retained, 84 not yet screened in these passes. No new or retired IDs.
