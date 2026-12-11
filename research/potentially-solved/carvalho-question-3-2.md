# Carvalho, Question 3.2 — stable images in finitely generated virtually abelian groups

**Status:** complete mathematical algorithm for the literal question in the preprint's effective input model; research draft, not independently reviewed; priority not established. Prepared 12 December 2026.

**Source.** André Carvalho, [arXiv:2306.12563v1, p. 7, Question 3.2](https://arxiv.org/pdf/2306.12563#page=7) (2023), later [Journal of Algebra](https://www.sciencedirect.com/science/article/abs/pii/S0021869324004800). The preprint explicitly suggests the free-abelian reduction; §2.1 describes the effective virtually abelian input model. Full journal text not rechecked.

**Theorem.** There is an algorithm which, on input a finitely generated virtually abelian group \(G\) and an endomorphism \(\varphi\), computes a finite generating set and an effective coset description of
\[
S(\varphi)=\bigcap_{n\ge0}\varphi^n(G).
\]

## 1. Effective coordinates

Use the input convention of Carvalho, §2.1: a fully invariant normal free abelian subgroup \(A\cong\mathbb Z^m\) of finite index, with a basis, coset representatives, and multiplication/normal-form data. Such a subgroup can be obtained effectively from a given virtually abelian decomposition: take the intersection of all normal subgroups of index at most the index of the normal core of a free abelian finite-index subgroup. There are finitely many, enumerable via maps to finite groups and their kernels. This intersection is fully invariant, since inverse images of a normal subgroup of index at most \(d\) are normal of index at most \(d\). It is contained in the core and is therefore free abelian. Standard finite-index subgroup algorithms compute generators and a basis using the initial abelian coordinates. This is also the construction referenced in Carvalho's Lemma 2.3 and §2.1.

If only a finite presentation with the promise of virtual abelianness is given, one can first enumerate finite-index subgroups via finite permutation actions and their Reidemeister–Schreier presentations. Dovetail searches for certificates that all pairs of subgroup generators commute. Some search terminates because a finite-index abelian subgroup exists. Compute its finitely generated abelian structure, then a torsion-free finite-index subgroup, and proceed as above. Word and normal-form computations are effective in the resulting finite extension (or using standard finite-index algorithms). The endomorphism is given by generator images. Thus no undecidable recognition problem is assumed solved.

## 2. Reduce to fixed cosets

Let \(\pi:G\to G/A\), and let \(\bar\varphi\) be the induced endomorphism of this finite group. Compute its stable image \(C\), and set \(H=\pi^{-1}(C)\). Choose \(N\ge0\) such that \(\bar\varphi^N(G/A)=C\). Then \(\varphi^N(G)\subseteq H\subseteq G\), and \(H\) is \(\varphi\)-invariant. For every \(n\),
\[
\varphi^{n+N}(G)\subseteq\varphi^n(H)\subseteq\varphi^n(G).
\]
Intersecting over \(n\) gives \(S(\varphi|_H)=S(\varphi)\).

The restriction \(\bar\varphi|_C\) is a permutation automorphism. Let \(\ell\ge1\) be its order and put \(\psi=\varphi^\ell|_H\). The sequence of exponents \(\ell n\) is cofinal, so \(S(\psi)=S(\varphi)\). Every coset \(Ag_i\) in \(H/A\) is now preserved by \(\psi\).

## 3. Affine linearization and exact computation

In the chosen basis write \(\psi|_A(x)=Mx\), with \(M\in M_m(\mathbb Z)\). For each representative \(g_i\), compute \(b_i\in\mathbb Z^m\) from \(\psi(g_i)=b_i g_i\) (the subgroup \(A\) is written additively). Then
\[
\psi(xg_i)=(Mx+b_i)g_i.
\]
Write \(T_i(x)=Mx+b_i\). Because \(\psi\) fixes all cosets of \(A\) in \(H\), no other coset can map to \(Ag_i\). Therefore
\[
S(\psi)\cap Ag_i=\{xg_i:x\in S(T_i)\},
\quad S(T_i)=\bigcap_{n\ge0}T_i^n(\mathbb Z^m).
\]

Introduce the augmented integer matrix
\[
\widetilde M_i=\begin{pmatrix}M&b_i\\0&1\end{pmatrix}.
\]
It preserves the last coordinate. For every \(n\), membership of \((x,1)\) in \(\widetilde M_i^n\mathbb Z^{m+1}\) is equivalent to membership of \(x\) in \(T_i^n(\mathbb Z^m)\): every preimage of a vector with last coordinate 1 also has last coordinate 1. Thus
\[
S(T_i)=\{x:(x,1)\in S(\widetilde M_i)\}.
\]
The exact integer-matrix algorithm from [Question 3.3](carvalho-question-3-3.md) computes a basis for \(S(\widetilde M_i)\). To find its section at last coordinate 1, solve a single integer linear equation on the basis coefficients; Smith normal form or the extended Euclidean algorithm decides emptiness and produces a point \(x_i\) if nonempty.

Each \(T_i^n(\mathbb Z^m)\) is a coset of \(M^n\mathbb Z^m\). If its nested intersection contains \(x_i\), subtracting this point gives precisely \(\bigcap_n M^n\mathbb Z^m=S(M)\). Hence
\[
S(\varphi)=\bigsqcup_{i\in I}\{(x_i+s)g_i:s\in S(M)\},
\]
where \(I\) is the computed set of nonempty sections. The identity coset has \(b_i=0\) when its representative is 1, hence contributes \(S(M)\). The output generators are a basis of \(S(M)\) in \(A\), together with the finitely many representatives \(x_i g_i\). They belong to the stable image and generate every displayed coset; because the stable image is a subgroup, they generate exactly it. The same description gives a membership algorithm.

This proves the theorem, including noninjective endomorphisms and rank zero.

## 4. Consequence for the φ-spectrum

Carvalho explicitly states on p. 12 (after Corollary 4.11, and again in §6) that an affirmative answer to Question 3.2 yields the virtually abelian version of his Theorem 4.7. Applying the just-proved membership algorithm supplies that hypothesis. In the notation and hypotheses of that theorem, the finite-subset φ-spectrum is computable for finitely generated virtually abelian groups. This is a consequence of the author's extension argument, not a separate independent open problem claimed as new.

## Provenance and limits

The finite-ascent result [U-20261211-02](https://github.com/555tery/quandle-orbit-series/issues/6#issuecomment-7499056561) motivates the integer-matrix algorithm; its necessary special case is proved in the companion note. The affine embedding in one more dimension and finite coset reduction above give the extra argument needed for Question 3.2. Classical linear algebra and the reduction in the original article are credited. Independent review, a complete priority search and a full comparison with the published version remain outstanding. AI-assisted research.
