# Carvalho, Question 3.3 — stable images of integer matrices

**Status:** complete mathematical argument for the literal question; research draft, not independently reviewed and not a priority claim. Prepared 12 December 2026.

**Source.** André Carvalho, *Quantifying Brinkmann's problem: relative φ-order and φ-spectrum*, [arXiv:2306.12563v1, p. 7, Question 3.3](https://arxiv.org/pdf/2306.12563#page=7), 21 June 2023. The later journal title is [*Quantifying orbit detection: φ-order and φ-spectrum*](https://www.sciencedirect.com/science/article/abs/pii/S0021869324004800). The preprint question was checked; the full journal text was not rechecked.

**Question.** Given an integer matrix \(Q\in M_m(\mathbb Z)\), compute a finite basis of \(S(Q)=\bigcap_{n\ge0}Q^n\mathbb Z^m\).

## Theorem

Factor the characteristic polynomial into monic irreducible integer polynomials:
\[
\chi_Q(t)=\prod_i f_i(t)^{e_i},\qquad
u(t)=\prod_{|f_i(0)|=1} f_i(t)^{e_i}.
\]
An empty product equals 1. Then
\[
\boxed{S(Q)=\ker_{\mathbb Z^m}u(Q).}
\]
In particular this subgroup is saturated and has rank \(\deg u\).

## Proof

First recall the finite-ascent lemma, a special case of the repository result [U-20261211-02](https://github.com/555tery/quandle-orbit-series/issues/6#issuecomment-7499056561). For an endomorphism \(D\) of an abelian group, suppose \(\ker D^r=\ker D^{r+1}\) for some finite \(r\). Then \(D\) is injective on \(D^rG\). For any \(x\in\bigcap_n D^nG\), for each \(n\ge r\) there is a preimage \(y_n\in D^nG\) with \(Dy_n=x\). All \(y_n\) coincide by injectivity on \(D^rG\); their common value lies in the intersection. Thus \(D\) restricts to an automorphism of its stable image. For integer matrices the ascending chain of rational kernels stabilizes by dimension, and intersecting with \(\mathbb Z^m\) gives the needed integral kernel equality.

Now \(S=S(Q)\) is a finitely generated free abelian subgroup of \(\mathbb Z^m\), and \(Q|_S\) is an automorphism. Its matrix in any integral basis of \(S\) has determinant \(\pm1\), so its monic characteristic polynomial \(v(t)\) has constant term \(\pm1\) (with \(v=1\) for rank zero). The rational subspace \(S\otimes\mathbb Q\) is invariant under \(Q\), hence \(v\) divides \(\chi_Q\) over \(\mathbb Q[t]\). By Gauss's lemma all its monic irreducible factors are among the \(f_i\), with multiplicities at most \(e_i\). Since their constant terms are integers and their product, counted with multiplicity, is \(\pm1\), every factor has constant term \(\pm1\). Consequently \(v\mid u\). Cayley–Hamilton gives \(u(Q)S=0\).

Conversely, put \(L=\ker_{\mathbb Z^m}u(Q)\). If \(u=1\) then \(L=0\). Otherwise write \(u(t)=c+t h(t)\) with \(c=\pm1\) and \(h\in\mathbb Z[t]\). On \(L\) one has \(Q(-c^{-1}h(Q))=1=(-c^{-1}h(Q))Q\). Both operators preserve \(L\) and are integral. Thus \(Q|_L\) is an automorphism, and \(L=Q^nL\subseteq Q^n\mathbb Z^m\) for every \(n\). This proves \(L=S\).

The kernel of any integer matrix is saturated: \(kx\in L\) for a nonzero integer \(k\) implies \(ku(Q)x=0\), hence \(u(Q)x=0\). The rational primary decomposition of \(Q\) shows that the kernel of \(u(Q)\) is exactly the sum of the \(f_i\)-primary spaces for \(|f_i(0)|=1\), each of dimension \(e_i\deg f_i\). This proves the rank formula. Saturation yields a direct summand as an abelian group, not necessarily a \(Q\)-invariant complement.

## Effective algorithm

1. Compute \(\chi_Q\) and factor it over \(\mathbb Q\), normalizing the factors to monic integer polynomials.
2. Form \(u\) by retaining exactly the factors with unit constant term, including their full multiplicities.
3. Evaluate the matrix \(C=u(Q)\) exactly over \(\mathbb Z\).
4. Compute Smith normal form \(UCV=\Delta\) with \(U,V\) unimodular. The columns of \(V\) corresponding to zero diagonal entries of \(\Delta\) form a basis of \(S(Q)\).

All steps terminate; no search for a finite plateau of the image chain is needed. The formula includes singular matrices and arbitrary Jordan blocks.

Example: \(Q=\mathrm{diag}(\begin{smallmatrix}0&1\\1&1\end{smallmatrix},3)\) has \(u=t^2-t-1\) and \(S(Q)=\mathbb Z^2\times 0\). In contrast \(Q=[2]\) has \(u=1\) and stable image zero. Unit factors need not be cyclotomic.

This gives a full affirmative answer to Question 3.3 in the preprint. The stable-image automorphy step can also be proved directly as above; Carvalho already observes eventual injectivity. The spectral formula and algorithm use classical primary decomposition and integer linear algebra. A full priority search and independent specialist review remain outstanding.

**Related:** [Question 3.2](carvalho-question-3-2.md). AI-assisted research.
