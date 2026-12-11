# Bou-Rabee–Hooper, Question 1(d): a residually finite, non-finitely-presented primitive-torsion group

**Status:** full negative answer to the universal question, including its residually finite variant, by an explicit witness at \((r,k)=(2,10)\). More generally the same construction applies to the parameters below. The claim is not a classification of all \((r,k)\), nor a proof of the separate conjecture about finite presentability of the universal quotient \(F_2/P_k\). Historical priority of the application is not established.

**Source:** Bou-Rabee–Hooper, *The Extrinsic Primitive Torsion Problem*, AGT 20 (2020), 3329–3376, [arXiv:1708.02093v3, Question 1(d), p. 1](https://arxiv.org/abs/1708.02093v3). Given an image of \(F_r\) in which every primitive element of \(F_r\) has image of order dividing \(k\), must the image be finitely presented? What if it is residually finite?

## 1. Wreath-product lift lemma

Let \(\Gamma=\langle x_1,\ldots,x_r\rangle\) be an infinite residually finite image of \(F_r\), with the images of every primitive word having order dividing \(d\). Let \(m\ge2\). Then there is a residually finite image \(H\) of the same \(F_r\) in which every primitive word has image of order dividing \(dm\), but \(H\) is not finitely presented.

**Proof.** Write \(W=C_m^{(\Gamma)}\rtimes\Gamma=C_m\wr\Gamma\), where the base consists of finitely supported functions with additive values in \(C_m=\mathbb Z/m\mathbb Z\), and \((g\cdot f)(v)=f(g^{-1}v)\). Let \(\delta_v\) be the function with value \(1\) at \(v\) and zero elsewhere. Define
\[
a_1=(\delta_1,x_1),\qquad a_i=(0,x_i)\quad(2\le i\le r),\qquad H=\langle a_1,\ldots,a_r\rangle.
\]
Projection of \(H\) to \(\Gamma\) is onto. For every primitive word \(w\), the projection of \(w(a_1,\ldots,a_r)^d\) is trivial, hence this element lies in the base of exponent dividing \(m\). Therefore \(w(a_1,\ldots,a_r)^{dm}=1\).

If \(e=\operatorname{ord}(x_1)\), then \(1\le e\le d\), and
\[
u=a_1^e=(\delta_1+\delta_{x_1}+\cdots+\delta_{x_1^{e-1}},1)\ne1.
\]
The support points are distinct, including the case \(e=1\). Thus \(H\) has infinite projection to \(\Gamma\) and nontrivial intersection with the base. Theorem 1.1 of Genevois–Tessera, [*A note on morphisms to wreath products*, arXiv:2110.09822](https://arxiv.org/abs/2110.09822) (2021 preprint; [journal publication, DOI:10.1017/S0305004125101709](https://doi.org/10.1017/S0305004125101709)), applied to the inclusion \(H\hookrightarrow W\), rules out finite presentability: if \(H\) were finitely presented then the kernel of this inclusion would contain a nonabelian free subgroup, a contradiction.

For residual finiteness, an element \((f,g)\in W\) with \(g\ne1\) is separated by a finite quotient of \(\Gamma\). If \(g=1\) and \(f\ne0\), choose a finite quotient \(q:\Gamma\to Q\) injective on the finite support of \(f\); this exists by residual finiteness and taking a product of finitely many separating maps. Push functions forward by \(q_*f(v)=\sum_{q(x)=v}f(x)\). This is equivariant, so \((f,g)\mapsto(q_*f,q(g))\) is a homomorphism to the finite wreath product \(C_m\wr Q\). The selected \(f\) has nonzero image. Hence \(W\), and its subgroup \(H\), are residually finite. This proves the lemma.

## 2. Elementary proof of the finite-presentation obstruction

For completeness the special non-finite-presentability argument can be proved without using the full Genevois–Tessera theorem, using the established graph-product truncation method.

Use a left-invariant word metric on the finitely generated group \(\Gamma\). For each integer \(R\ge0\), let
\[
B_R=\langle t_v\ (v\in\Gamma)\mid t_v^m=1,\ [t_v,t_w]=1\text{ for }0<\operatorname{dist}(v,w)\le R\rangle.
\]
The regular left action of \(\Gamma\) preserves the graph, so \(W_R=B_R\rtimes\Gamma\) maps onto \(W\) by sending \(t_v\) to \(\delta_v\). Lift \(a_1\) to \((t_1,x_1)\) and the other generators to \((1,x_i)\). Any finite family of words that are trivial in \(H\) evaluates trivially on these lifts for sufficiently large \(R\). Indeed, each word's expanded base part involves finitely many positions in \(\Gamma\); once these form a clique, the corresponding \(t_v\)'s commute, and the zero lamp exponents modulo \(m\) prove the relation. The top projection is unchanged.

Suppose \(H\) were finitely presented. A finite presentation exists on its displayed generating tuple, so some \(R\) satisfies all defining relations on the lifted tuple. This gives a homomorphism \(H\to W_R\) sending the generators to the lifts. Its composition with \(W_R\to W\) is the original inclusion. In particular every relation of \(H\) must hold on the lifted tuple.

Let \(A=\{1,x_1,\ldots,x_1^{e-1}\}\); the lift of \(u=a_1^e\) is a product of the \(t_v\) for \(v\in A\), each appearing once. Choose \(g\in\Gamma\) so far away that \(\operatorname{dist}(v,gw)>R\) for all \(v,w\in A\). This is possible since the forbidden set of \(g\)'s is finite. Choose \(h\in H\) projecting to \(g\). In \(H\), \(u\) and \(huh^{-1}\) are both base elements and commute. The lift of \(h\) has the form \((c,g)\). The corresponding conjugate of the lifted \(u\) in \(W_R\) is \(c(g\cdot u_R)c^{-1}\) in \(B_R\).

Choose one vertex \(v\in A\) and one \(w\in gA\). Since they are not adjacent, killing every other vertex group defines a retraction of \(B_R\) onto \(C_m*C_m=\langle s\rangle*\langle t\rangle\). Under it the two elements become \(s\) and \(c't(c')^{-1}\). They cannot commute: the centralizer of the nonidentity generator \(s\) in the free product is \(\langle s\rangle\) (by the reduced-word normal form), whereas \(c't(c')^{-1}\) has nonzero second coordinate in the abelianization \(C_m\times C_m\). Contradiction. Thus no finite presentation exists.

The truncation method is classical in this context; compare Cornulier–Kar (2011) and Genevois–Tessera, cited above. This proof specializes it to the marked primitive-torsion lift.

## 3. Application to C-137 and larger parameter range

The [C-137 matrix certificate](bou-rabee-hooper-table-conjecture.md) supplies an infinite residually finite group \(\Gamma=\langle X,Y\rangle\) in which primitive words have fifth power 1. Apply the lemma with \(r=2,d=5,m=2\). The explicit generators are \((\delta_1,X),(0,Y)\), and \(X\) has order 5 (its block eigenvalues include a primitive fifth root). This yields the claimed counterexample for \((2,10)\). In fact its projection \(\Gamma\) is not virtually solvable, so the same \(H\) is not virtually solvable.

Bou-Rabee–Hooper themselves prove the existence of infinite complex linear images of \(F_2/P_d\) for every \(d\ge4\) (introduction and §3). These images are finitely generated and residually finite by Mal'cev's theorem. The lemma therefore gives a negative answer to Question 1(d), with residual finiteness, for every \(r=2,\ k=dm\) with \(d\ge4,\ m\ge2\). It does not settle the cases \(k=5,6,7,9\), prime \(k\), or other ranks in general.

## 4. Scope and attribution

This solves the universal finite-presentability assertion by counterexamples. A quotient that is not finitely presented does not imply its source is not finitely presented; consequently the separate conjecture \(F_2/P_k\) is not finitely presented for all \(k\ge6\) is not settled by this argument. Intrinsic Question 2 is not settled: a primitive element in the image group need not lift to a primitive word in the chosen free group. The result uses published wreath-product theory and an infinite primitive-torsion image, already available in the authors' article; C-137 supplies an explicit seed and failure of virtual solvability. The exact application needs a separate priority audit. No independent review or formal certification. AI-assisted research, 12 December 2026.
