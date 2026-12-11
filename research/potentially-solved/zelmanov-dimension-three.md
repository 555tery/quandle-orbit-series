# Constant primitive characteristic polynomials in dimension three

**Status (12 December 2026):** complete elementary proof in dimension three for all ranks \(n\ge3\), including the formerly uncovered \(n=d=3\). Not a resolution of the conjecture in arbitrary dimension; independent review and historical priority remain outstanding.

**Source:** Gelander, [*Aut(F_n) actions on representation spaces*, arXiv:2212.11857v2, §4, p. 8](https://arxiv.org/pdf/2212.11857#page=8), attributes the common-characteristic-polynomial conjecture to Zelmanov. The original 1999 text has not been verified. This theorem uses the precise rank condition below. Compare Gelander's Theorem 7.7 for primitive-unipotent representations admitting a regular-unipotent free basis, and Avni–Gelander, [*Cosets with constant characteristic polynomial*, arXiv:2609.27204](https://arxiv.org/abs/2609.27204). The latter full text was inaccessible during this pass; the following proof does not depend on it. We credit Bou-Rabee–Hooper's published identification of \(F_2/P_3\) with the finite Heisenberg group, a result used below.

## Theorem

Suppose \(n\ge3\) and \(\rho:F_n\to GL_3(\mathbb C)\) maps all primitive words to matrices with the same characteristic polynomial. Then the entire image is conjugate into \(U_3(\mathbb C)\), the upper unitriangular group. In particular it is nilpotent of class at most two.

## 1. Common polynomial and proper-factor trace obstruction

Write \(c\) for the common trace, and \(\delta\) for the common determinant. The product of two distinct free generators is primitive, so \(\delta^2=\delta\), hence \(\delta=1\). The inverse of a primitive word is primitive, so the second elementary symmetric function equals the common trace, by the identity \(\operatorname{tr}(A^{-1})=e_2(A)/\det A\). Thus the polynomial is
\[
P(t)=t^3-ct^2+ct-1.
\]

For any proper free factor \(F'\) choose a free basis of \(F_n\) extending a basis of \(F'\), and let \(C\) be the matrix of a generator outside it. Let \(H=\rho(F')\), \(\mathcal A=\operatorname{span}_{\mathbb C}H\), and \(I=\operatorname{span}_{\mathbb C}\{h-1:h\in H\}\). Then \(I\) is a two-sided ideal of the unital matrix algebra \(\mathcal A\), since left or right multiplication by a group element carries every difference into its span. The primitive words \(xw\) for \(w\in F'\) show
\[
\operatorname{tr}(CI)=0.
\]
If \(H\) acted irreducibly in dimension three, Burnside's matrix algebra theorem would imply \(\mathcal A=M_3(\mathbb C)\). The nonzero ideal \(I\) would equal the entire algebra, contradicting invertibility of \(C\) by nondegeneracy of the trace pairing. Thus every proper free factor has reducible image. This part is valid in arbitrary dimension at least two.

**Additional lemma.** If the common primitive trace is nonzero, every proper free factor has the trivial representation as a composition factor of its action on the ambient vector space, in any dimension.

Indeed \(\operatorname{tr}(C)=c\ne0\) implies \(I\) is proper, since otherwise \(1\in I\). Suppose none of the finitely many irreducible composition factors of the \(\mathcal A\)-module is trivial as an \(H\)-module. On each factor the image of \(\mathcal A\) is the entire matrix algebra by Burnside's theorem, and the image of \(I\) is a nonzero two-sided ideal (some group element acts differently from the identity). Thus that ideal image contains the identity. For each factor the determinant of the induced linear operator of \(i\in I\) is a polynomial on the vector space \(I\) that is not identically zero. The product of these finitely many polynomials is not zero over \(\mathbb C\), so choose one \(i\) invertible on every factor. It is then invertible on the original space by block triangularity. Cayley–Hamilton gives \(i^{-1}\in\mathcal A\), implying \(1\in I\), a contradiction. This proves the lemma.

## 2. Restrict the common trace to three possibilities

For \(c\ne0\), take any pair of distinct basis generators with matrices \(A,B\). Their rank-two free factor is proper, so by the lemma the semisimplification of its three-dimensional representation contains a trivial one-dimensional factor. Remove one such factor, retaining a two-dimensional representation, with matrices \(M,N\) for the pair. Every primitive word of that rank-two factor is primitive in \(F_n\). On the two-dimensional summand the determinant is 1 and trace is \(s=c-1\) for each such word. The classical \(SL_2\) trace identity
\[
\operatorname{tr}(M)\operatorname{tr}(N)
=\operatorname{tr}(MN)+\operatorname{tr}(MN^{-1})
\]
and primitivity of the two products give \(s^2=2s\). Thus \(s=0\) or \(s=2\). Including the previously excluded zero trace case,
\[
c\in\{0,1,3\}.
\]

## 3. A trace-pairing obstruction to reducibility for \(c=0,1\)

Select three distinct free generators. For every subset \(S\) of these three indices take the ordered product \(w_S\) and \(M_S=\rho(w_S)\) (including the identity for the empty subset). If \(S\ne T\), the word \(w_S w_T^{-1}\) contains some generator exactly once, with exponent \(+1\) or \(-1\), and therefore is primitive. Consequently the eight-by-eight matrix
\[
Q_{S,T}=\operatorname{tr}(M_S M_T^{-1})
\]
equals \((3-c)I_8+c\mathbf 1\mathbf 1^{\mathsf T}\), with eigenvalues \(3-c\) (multiplicity seven) and \(3+7c\). For \(c=0\) or \(1\), its rank is eight. In particular the span of the eight \(M_S\) has dimension at least eight, because the matrix factors through the trace pairing with the eight \(M_T^{-1}\). If the selected triple had a common proper invariant subspace of dimension 1 or 2, its matrices would belong to a block upper triangular matrix algebra of dimension \(9-1\cdot2=7\). This contradicts the rank-eight certificate. In particular a reducible full image is also impossible for these traces.

## 4. Exclude \(c=0\)

Here \(P(t)=t^3-1\), so every primitive image has order dividing three. For every pair of distinct free generators its rank-two factor therefore has image a quotient of the finite Heisenberg group \(H(\mathbb Z/3)\) of order 27: this is Bou-Rabee–Hooper's identification \(F_2/P_3\cong H(\mathbb Z/3)\), see [*The Extrinsic Primitive Torsion Problem*, Table 1 and §2](https://arxiv.org/pdf/1708.02093#page=2).

The pair representation is reducible by Section 1 and completely reducible by Maschke's theorem. Every nontrivial irreducible complex representation of this group has dimension either one or three. For the only needed exclusion, a two-dimensional irreducible representation would send the central commutator to a scalar cube root of unity by Schur's lemma; its determinant must be one since it is a commutator, so the scalar must be one. It then factors through an abelian group and cannot be irreducible in dimension two. Thus the reducible three-dimensional pair representation consists entirely of characters. Its two generator matrices commute.

All distinct generator pairs commute, so the full image is reducible by simultaneous triangularizability of commuting complex matrices (indeed here each generator has order dividing three). This contradicts Section 3.

## 5. Exclude \(c=1\)

Now \(P(t)=(t-1)(t^2+1)\). Every primitive image has three distinct eigenvalues, with a unique one-dimensional fixed space and a unique fixed covector line in the dual.

For a pair of basis generators \(A,B\), the two-dimensional representation \(M,N\) in Section 2 has determinant one and trace zero for \(M,N,MN\). Cayley–Hamilton gives \(M^2=N^2=-I\); polarization of the trace-zero two-by-two Cayley–Hamilton identity gives \(MN+NM=\operatorname{tr}(MN)I=0\). There is no common invariant line for \(M,N\), since their actions on such a line would be nonzero commuting scalars and could not anticommute. Hence that two-dimensional summand is irreducible. The pair representation in dimension three has precisely two composition factors, of dimensions one (trivial) and two (irreducible). Therefore either the trivial factor is an invariant line, or it is a quotient by an invariant plane. In other words, the pair has a common fixed line or a common fixed covector line.

For every generator \(A_i\), write \(L_i\) for its unique fixed line, and \(L_i^*\) for its unique fixed covector line. For every pair \(i,j\) either \(L_i=L_j\) or \(L_i^*=L_j^*\). An elementary pairwise-coordinate argument gives that all first coordinates agree, or all second coordinates agree: if \(L_i\ne L_j\) then \(L_i^*=L_j^*\), and any index with a different second coordinate would need its first coordinate to equal both different lines. Consequently the full image has a common invariant line or plane. Section 3 again gives a contradiction.

## 6. The unipotent case \(c=3\)

All primitive images are now unipotent. For each rank-two basis factor, use Section 2. The residual two-dimensional representation \(M,N\) has determinant one and trace two on \(M,N,MN\). If \(M=I\) the pair is triangularizable. Otherwise put \(M=\begin{pmatrix}1&1\\0&1\end{pmatrix}\); then \(\operatorname{tr}(MN)=\operatorname{tr}(N)+N_{21}\) forces \(N_{21}=0\). In both cases the two-dimensional representation is a sum of trivial composition factors. Together with the removed trivial factor, the original three-dimensional pair admits a full invariant flag with trivial action on the successive quotients. In particular all such pairs are simultaneously upper unitriangular.

If some primitive word has regular-unipotent image, choose a free basis containing it. Its unique complete invariant flag must be the invariant flag of each pair formed with another basis generator. Thus all generators preserve that same flag and are upper unitriangular.

Otherwise every primitive image \(A\) has \(\operatorname{rank}(A-I)\le1\), because a nonregular unipotent in dimension three is either identity or has Jordan type \((2,1)\). For two nonidentity basis images write \(A=I+u\alpha,\ B=I+v\beta\), with nonzero vectors and covectors, \(\alpha(u)=\beta(v)=0\). Since \(AB\) is primitive in the chosen basis,
\[
AB-I=u(\alpha+\alpha(v)\beta)+v\beta
\]
has rank at most one. If \(u,v\) and \(\alpha,\beta\) were both linearly independent, the right side would have rank two. Therefore each pair has equal image lines or equal kernel planes for its rank-one nilpotents. The pairwise-coordinate argument of Section 5 now gives a common image line or a common kernel plane for all nonidentity generators. In either case all products \((A_i-I)(A_j-I)\) vanish, since each individual rank-one nilpotent has square zero. The image consists of matrices \(I+N\) with \(N\) in the linear span of the \(A_i-I\), a square-zero algebra. Such matrices are simultaneously upper unitriangular, by taking a basis adapted to the sum of their images, which lies in their common kernel. The identity-generator cases cause no difficulty.

This proves the theorem without any regularity hypothesis or reliance on the 2026 dimension criterion.

## 7. General useful consequences

The trivial-composition-factor lemma in Section 1 is independent of dimension and uses only nonzero constant primitive trace. It also applies to every exterior power for which the corresponding common elementary symmetric coefficient is nonzero.

The subset-product matrix argument of Section 3 extends to \(2^n\) subsets in dimension \(d\), as in [the earlier exterior-power obstruction](zelmanov-rank-bound.md). Moreover if the original representation has composition factor dimensions \(d_1,\ldots,d_m\), the trace matrix is unchanged by passing to its semisimplification, and factors through the block-diagonal space of dimension \(\sum_i d_i^2\). Thus a common trace \(c\ne d\) forces
\[
2^n-1\le \sum_i d_i^2,
\]
and the right-hand side can be replaced by the dimension of the actual semisimple image algebra. If \(d+(2^n-1)c\ne0\), the stronger \(2^n\le\sum_i d_i^2\) holds. The same applies to exterior powers with their own composition factors. These refinements can be useful for the next dimension.

## Scope and credit

This closes the dimension-three case, not the unrestricted Zelmanov problem. The proof uses the elementary trace-pairing mechanism from the repository's dimension-two and rank-bound notes, ordinary representation theory, and Bou-Rabee–Hooper's established order-three primitive quotient. Gelander's regular-basis theorem covers a special case of the final primitive-unipotent step, and recent Avni–Gelander work must be compared before any novelty claim. The older original formulation and full recent companion papers were not obtained. No independent review or formal certification. AI-assisted research.
