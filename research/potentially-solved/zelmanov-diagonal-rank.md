# Constant primitive characteristic polynomials: the diagonal rank bound n >= d

Research draft, 12 December 2026. **Status:** self-contained extension of our dimension-two and dimension-three proofs to every \(n\ge\max(3,d)\). The original unrestricted conjecture remains open for \(3\le n<d\). Independent review and priority audit pending. The proof does not invoke the recent external primitive-unipotence dimension criterion.

## Theorem

Let \(n\ge\max(3,d)\), and let \(\rho:F_n\to GL_d(\mathbb C)\) have the same characteristic polynomial on every primitive word. Then \(\rho(F_n)\) is simultaneously upper unitriangular.

We use the existing [dimension two](zelmanov-dimension-two.md) and [dimension three](zelmanov-dimension-three.md) proofs as bases of induction (dimension one follows from multiplicativity and primitivity of a product of two distinct basis generators). In particular the dimension-three proof uses the published identification of the order-three primitive quotient in Bou-Rabee–Hooper. No new assertion about the original 1999 rank restrictions.

## 1. Nonzero common trace in the induction range

Let \(c\) be the common trace, and \(A_1,\ldots,A_n\) the generator images. For each subset \(S\) of the basis put \(M_S\) equal to the ordered product of its images. As in the previous [Gram bound](zelmanov-rank-bound.md), distinct subsets give a primitive difference word, so
\[
(\operatorname{tr}(M_SM_T^{-1}))_{S,T}=(d-c)I+c\mathbf 1\mathbf 1^{\mathsf T}.
\]
If \(c=0\), its rank is \(2^n\le d^2\). For \(n\ge d\ge5\), this is impossible, since \(2^d>d^2\). It is also impossible for \(d=4,n\ge5\).

For the remaining case \(d=n=4,c=0\), the sixteen \(M_S\) form a basis of \(M_4(\mathbb C)\) dual, up to scale four, to the sixteen inverse matrices under the trace pairing. If \(T\ne\{i\}\), then \(x_i^{-1}w_T^{-1}\) is primitive (either a generator occurs exactly once or \(T\) is empty). Hence \(A_i^{-1}\) pairs to zero with every inverse basis vector except that for \(\{i\}\), implying \(A_i^{-1}\) is a nonzero scalar multiple of \(A_i\). Thus \(A_i^2=sI\) for a nonzero scalar \(s\) independent of \(i\), since all the \(A_i\) have the same characteristic polynomial and are diagonalizable. Likewise for \(i<j\), the reverse product \(A_j A_i\) pairs to zero with all inverse basis vectors except that for \(\{i,j\}\): a symmetric-difference generator occurs exactly once. Consequently \(A_j A_i=\epsilon_{ij} A_i A_j\). As \(A_i^2\) is scalar, \(\epsilon_{ij}^2=1\).

Every primitive image has square \(sI\) because its common characteristic polynomial is square-free as a minimal polynomial divisor of \(t^2-s\): more explicitly \(c=0\) implies the two roots of \(t^2-s\) occur twice each in \(A_i\), and the common characteristic polynomial is \((t^2-s)^2\). **The characteristic polynomial alone would not ensure diagonalizability of every primitive image.** Instead apply the same inverse-pairing argument to any free basis containing the primitive word. This proves that every primitive image squares to a scalar, and equality of characteristic polynomials identifies that scalar with \(s\). In particular \((A_iA_j)^2=sI\), whereas the projective commutation gives \((A_iA_j)^2=\epsilon_{ij}s^2I\). Hence \(s=\epsilon_{ij}=\pm1\), the same for every pair. If \(s=1\), all matrices commute; their products cannot span the noncommutative full matrix algebra. If \(s=-1\), all pairs anticommute, and a product of three distinct generators squares to \(I\) (three swaps and three squares), contradicting that this product is primitive and has square \(-I\). Thus \(c=0\) is impossible also at \(d=n=4\).

## 2. Induction through trivial composition factors

Assume the theorem in dimension \(d-1\), and take \(n\ge d\ge4\). By Section 1 the common trace is nonzero. The [trivial-composition-factor lemma](zelmanov-dimension-three.md#1-common-polynomial-and-proper-factor-trace-obstruction) states that every proper free factor has a trivial one-dimensional composition factor under this representation. Recall its proof: if \(H\) is the image of the factor, \(\mathcal A=\operatorname{span}_{\mathbb C}H\) and \(I=\operatorname{span}\{h-1:h\in H\}\), then \(I\) is an ideal. For the image \(C\) of a complementary generator, primitivity of its product with every word of the factor gives \(\operatorname{tr}(CI)=0\), while \(\operatorname{tr}(C)\ne0\). Thus \(I\) is proper. If there were no trivial composition factor, its action on each irreducible composition factor would be the whole matrix algebra (Burnside's theorem); a generic element of \(I\) would be invertible on every factor and hence on the ambient space, impossible for a proper ideal by Cayley–Hamilton.

Now omit any one basis generator. The remaining rank \(n-1\) factor has a trivial composition factor. Remove it from the semisimplification to obtain a dimension \(d-1\) representation of \(F_{n-1}\), with common primitive characteristic polynomial \(P(t)/(t-1)\) because every primitive word of the factor is primitive in the full group. Since \(n-1\ge d-1\ge3\), induction shows all its composition factors are trivial. Thus the original representation of every such proper factor is upper unitriangular. In particular every generator has characteristic polynomial \((t-1)^d\), so the common polynomial is this polynomial.

Set \(N_i=A_i-I\). Every product of \(d\) of the \(N_i\) that omits an index is zero: choose a missing generator and a simultaneous upper-unitriangular basis for the corresponding proper factor, in which those \(N_i\) are strictly upper triangular.

## 3. Complete the induction on the entire image

If \(n>d\), every length-\(d\) product omits an index, so the nonunital algebra generated by all the \(N_i\) is nilpotent.

It remains to treat \(n=d\). For every permutation \(i_1,\ldots,i_d\) of the indices, put \(M=N_{i_1}\cdots N_{i_d}\). Then \(\operatorname{tr}(M)=0\): expand \(\operatorname{tr}(\prod_{j=1}^d(I+N_{i_j}))=d\), since the corresponding product of distinct free generators is primitive and unipotent. Every nonempty proper subset product in that expansion has zero trace, since it is in a strictly upper triangular algebra of a proper factor.

We show each \(M\) is nilpotent. Relabel indices so \(M=N_1\cdots N_d\). If \(M v=\lambda v\) with \(\lambda\ne0\), define \(v_1=v\), \(v_i=N_i\cdots N_d v\) for \(2\le i\le d\). All are nonzero, since \(N_1\cdots N_{i-1}v_i=\lambda v\) for \(i\ge2\). For each \(i\ge2\), using \(v=\lambda^{-1}Mv\), write \(N_j v_i=\lambda^{-1}N_j N_i\cdots N_d Mv\). The first \(d\) indices of this word are \(j,i,i+1,\ldots,d,1,\ldots,i-2\). If \(j\ne i-1\), they omit \(i-1\), so the product vanishes. For \(i=1\) the same argument with \(N_j M\) gives \(N_j v_1=0\) for \(j\ne d\). The exceptional actions are nonzero:
\[
N_d v_1=v_d,\quad N_1 v_2=\lambda v_1,\quad
N_{i-1}v_i=v_{i-1}\quad(3\le i\le d).
\]
Applying the respective \(N_j\) to a linear relation proves the \(d\) vectors \(v_i\) independent. They form a basis of the ambient \(d\)-space. In this basis \(M\) annihilates every \(v_i\) except \(v_1\) (already \(N_d v_i=0\) for \(i>1\)), and acts by \(\lambda\) on \(v_1\). This contradicts \(\operatorname{tr}(M)=0\). Thus \(M\) is nilpotent, and \(M^d=0\).

Finally consider any word in the \(N_i\) of length \(d^2\). If some consecutive block of length \(d\) repeats an index, it omits another index and the product is zero. Otherwise every such block is a permutation of all indices. Comparing consecutive overlapping blocks shows the sequence of indices is periodic with period \(d\). The entire product is therefore \(M^d=0\) for some permutation product \(M\). Thus the nonunital algebra generated by the \(N_i\) is nilpotent also when \(n=d\). In both cases each generator and its inverse belong to \(1+\mathcal N\) for this nilpotent algebra \(\mathcal N\), so every element of the image is unipotent. Kolchin's theorem, or the common-kernel flag of a nilpotent matrix algebra, gives simultaneous upper unitriangularity. This completes the induction.

## 4. Scope

This replaces the previous self-contained bound \(n\ge d^2\) by \(n\ge d\) for \(d\ge3\), using the prior low-dimensional proofs. It also improves the previous rank region derived from exterior powers plus an external dimension criterion. The smallest remaining pair in our general approach is \(n=3,d=4\). The recent Avni–Gelander paper [arXiv:2609.27204](https://arxiv.org/abs/2609.27204) has important related results on constant characteristic-polynomial cosets; its full text was inaccessible during this turn. No claim that this rank region is new in the literature; no independent review or formalization. AI-assisted research.
