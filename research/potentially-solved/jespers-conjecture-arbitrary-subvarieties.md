# Jespers et al., Conjecture (★): obstruction to the universal subvariety interpretation

**Status:** complete mathematical counterexample to the interpretation quantified over **all equational subvarieties** of nondegenerate bijective YBE solutions. The authors' phrase "in a given category" is not an explicit quantifier over every subvariety; do not claim that their intended collection of natural categories is thereby settled. The unrestricted ambient variety still has the affirmative proof candidate in [the free-YBE manuscript](../free-skew-braces/free-YBE-residual-finiteness.md). Priority and independent review remain open.

**Source:** Jespers–Letourmy–Properzi–Trombetti–Van Antwerpen, [arXiv:2606.27056v2, Introduction](https://arxiv.org/html/2606.27056v2#S1), Conjecture (★); §3.1 defines equational classes and Theorem 3.6 treats the variety of solutions with inverse operations.

## 1. Transfer theorem from group varieties to rack varieties

Use left racks: each \(L_a(b)=a\triangleright b\) is bijective and \(L_a\) is an automorphism of the rack. Let \(\mathcal W\) be an arbitrary group variety. Let \(\mathcal R_{\mathcal W}\) consist of all left racks with \(\operatorname{Inn}(R)=\langle L_a:a\in R\rangle\in\mathcal W\).

This is an equational class in the rack signature with inverse left translations. For each group identity \(w(x_1,\ldots,x_j)=1\) defining \(\mathcal W\), impose
\[
 w(L_{a_1},\ldots,L_{a_s})(z)=z
\]
for every group word obtained by substituting arbitrary group words in finitely many variables for the \(x_i\). Equivalently impose the identity scheme for all words in the verbal subgroup of the ordinary free group on countably many variables defining \(\mathcal W\). The scheme is necessary, and sufficient because every element of the inner group is a finite word in translations. Negative powers are rack inverse-operation terms. Merely requiring the original group identities on single translations without their word substitutions would not suffice in general.

**Theorem.** \(\mathcal R_{\mathcal W}\) is generated as a variety by its finite racks if and only if \(\mathcal W\) is generated as a variety by its finite groups.

**Proof.** For any nonempty set \(X\), let \(G=F_{\mathcal W}(X)\) be the relatively free group, and use \(s\) also for the image of its generator. The free rack in \(\mathcal R_{\mathcal W}\) on \(X\) has the explicit model
\[
T=X\times G,\qquad (s,g)\triangleright(t,h)=(t,gsg^{-1}h).
\]
Its left translations act on the second coordinate by left multiplication, so they are bijective. The relation \(L_{a\triangleright b}=L_aL_bL_a^{-1}\) follows from the displayed operation, proving self-distributivity. The inner group is naturally isomorphic to \(G\): all left multiplications by the generators occur at \((s,1)\), and the action on the second coordinate is faithful. Thus the rack belongs to \(\mathcal R_{\mathcal W}\).

To prove the universal property, let \(f:X\to R\) for \(R\in\mathcal R_{\mathcal W}\). Freeness of \(G\) gives the group map \(\eta:G\to\operatorname{Inn}(R)\) with \(\eta(s)=L_{f(s)}\). Define
\[
q(s,g)=\eta(g)f(s).
\]
Since any rack automorphism \(A\) satisfies \(L_{A(a)}=A L_a A^{-1}\), this is a rack morphism:
\[
L_{q(s,g)}q(t,h)
=\eta(g)\eta(s)\eta(g)^{-1}\eta(h) f(t)
=q(t,gsg^{-1}h).
\]
It is unique because the generator points \((s,1)\) generate \(T\) using left translations by these points and their inverses.

For finite nonempty \(X\), if \(G\) is residually finite then \(T\) is residually finite: for any finite quotient \(G\to K\) the same formula on \(X\times K\) gives a finite rack in the class. Different first coordinates remain different, and unequal group coordinates can be separated by choice of \(K\).

Conversely, if \(G\) has a nonidentity element \(g\) in its finite residual, fix \(s\in X\). The distinct points \((s,1),(s,g)\) have the same image under every morphism to a finite rack in the class: its associated \(\eta\) maps into a finite group in \(\mathcal W\), hence \(\eta(g)=1\). So the free rack is not residually finite.

The standard free-object characterization of generation by finite algebras (every failed identity is witnessed in a finitely generated free algebra) now proves the equivalence. This also identifies precisely the obstruction in the free-rack model: replacing the ordinary free group by a relatively free one may destroy finite separation.

## 2. A concrete negative example

Take \(\mathcal W\) to be the group variety of exponent dividing \(n=1009\). The relatively free two-generator group \(B(2,n)\) is infinite by the classical Novikov–Adian theorem, whereas the restricted Burnside theorem of Zelmanov gives a finite universal two-generated finite group \(R(2,n)\) of exponent dividing \(n\). Thus there is a word \(w\in F(a,b)\) that evaluates to 1 in every finite group of exponent dividing \(n\), but is nonidentity in \(B(2,n)\). This follows by choosing a nonidentity element of the kernel of \(B(2,n)\to R(2,n)\). For arbitrary finite groups, every evaluation of two variables generates a two-generated subgroup, so the same word is a law there.

Every rack in \(\mathcal R_{\mathcal W}\) gives a nondegenerate bijective YBE solution
\[
r(a,b)=(a\triangleright b,a)
\]
with inverse \(r^{-1}(u,v)=(v,L_v^{-1}(u))\). In the YBE signature of Jespers et al., this is specified by the identity \(\rho(a,b)=a\); the remaining operations recover the left rack and its inverse translations. Together with the inner-group identity scheme of Section 1 this gives an equational subvariety \(\mathcal E_n\) of the full solution variety.

Every finite member of \(\mathcal E_n\) satisfies the term identity
\[
w(L_x,L_y)(z)=z
\]
because its inner group is finite and of exponent dividing \(n\). But the free rack \(X\times B(2,n)\) for \(X=\{a,b\}\) does not satisfy it: substitute \(x=(a,1),y=(b,1),z=(a,1)\); the result is \((a,w(a,b))\ne(a,1)\). This gives a genuine identity valid in all finite members of the chosen equational class, but not in all members.

## 3. The obstruction even within the quandle/strong-biquandle sector

For any group \(G\), construct an augmented left quandle \(Q=G_{\rm conj}\sqcup G_{\rm reg}\), a disjoint union of two copies of \(G\). Give it the left \(G\)-action by conjugation on the first copy and left multiplication on the second. Define \(p:Q\to G\) by \(p(a)=a\) on the conjugation copy and \(p(a)=1\) on the regular copy. It is equivariant, \(p(g\cdot a)=g p(a)g^{-1}\), and \(p(a)\cdot a=a\). Set
\[
a\triangleright b=p(a)\cdot b.
\]
Equivariance proves the rack identity, the fixed-point property proves idempotence, and the left translations are permutations. The inner group is isomorphic to \(G\), because \(p\) is onto and the regular action is faithful.

Taking \(G=B(2,1009)\) and the same word \(w\) gives failure of \(w(L_x,L_y)(z)=z\) on the regular copy when \(x,y\) are the two generators in the conjugation copy. On every finite quandle with inner group of exponent dividing \(1009\), that identity holds. The associated solution is a strong biquandle since its fixed pairs are exactly \((a,a)\). Hence even a quandle subvariety, embedded as these YBE solutions, can fail generation by its finite members.

## 4. Scope

- Positive: the [unrestricted free rack/twist construction](../free-skew-braces/free-YBE-residual-finiteness.md) gives a candidate proof for the full category of nondegenerate bijective solutions.
- Negative: no theorem can assert generation by finite objects for *every* equational subvariety of that category. The example uses an infinite identity scheme; it makes no claim specifically about finitely axiomatized subvarieties.
- This is not a counterexample to Van Name's question on the full variety of arbitrary YBE algebras: an identity holding in finite members of one subvariety need not hold in all finite members of a larger variety.
- Whether Jespers et al. intend all subvarieties or certain natural categories needs clarification. There is no contradiction with their Theorem D for the specified right-nilpotent category.
- Classical ingredients: Novikov–Adian on infinite free Burnside groups (see [Burnside group, Encyclopedia of Mathematics](https://encyclopediaofmath.org/wiki/Burnside_group)); Zelmanov's restricted Burnside theorem (see [MacTutor Burnside problem](https://mathshistory.st-andrews.ac.uk/HistTopics/Burnside_problem/)); standard rack and augmented-rack constructions. The transfer theorem is inspired by the repository's free rack model in Q-21. Targeted searches did not establish priority; no independent review or formal certification. AI-assisted research, 12 December 2026.
