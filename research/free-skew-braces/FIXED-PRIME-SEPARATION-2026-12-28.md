# Fixed-prime finite separation for free skew braces and YBE solutions

Research note, 28 December 2026. New proof candidate, independently checked by two additional Astra mathematical reviewers. This is a strengthening of the finite quotient argument in JLP Theorem 5.4, not a new assertion of ordinary residual-p finiteness of free groups. No independent human review or priority claim.

**Theorem.** Fix any prime p. For every n≥1, each free skew brace B_n in RN_n is residually finite within the right-nilpotent skew braces of class at most n whose cardinality is a power of p. Consequently every unrestricted free skew brace is residually finite within the finite right-nilpotent skew braces of p-power cardinality. For each fixed p, the class of finite right-nilpotent bijective nondegenerate YBE solutions of p-power cardinality already generates the full variety of solutions.

## Proof of the bounded-class case

It suffices to treat finite nonempty X: each element of a free object has finite generator support and the free object on that finite subset is a retract of the large one. For n=1, a free right-nilpotent skew brace of class at most 1 is the trivial brace on F(X), the ordinary free group, which is residually a finite p-group.

Assume the result for n−1. Use the relative basis S_n=\{λ_g(x):g∈(B_{n−1},∘),x∈X\} of [JLP Proposition 5.2 and Corollary 4.16](https://arxiv.org/html/2606.27056v2#S5.SS1), as in the [relative free-solution note](RNS-FULL-2026-12-28.md). Let w be a nonzero element, expressed as a reduced additive group word in finitely many basis letters. A finite quotient brace E of B_{n−1} of p-power order in RN_{n−1} can be chosen to separate all distinct group indices occurring among those letters. To do this, choose finite separating quotients for each pair and take the image of B_{n−1} in their direct product; this image is again a finite RN_{n−1} brace of p-power order. Denote the quotient by η:B_{n−1}→E and the image of a generator x by x_E.

Make the finite set U=E×X into a permutation table by putting

$$u(g,x)=\lambda_g^E(x_E),\qquad L_{(g,x)}(h,y)=(u(g,x)\circ h,y).$$

The row maps are permutations. The diagonal sends (g,x) to (u(g,x)^{\circ-1}∘g,x). To find its inverse at (h,x), set c=u(g,x). Then g=c∘h and c=λ_c^E(λ_h^E(x_E)), which is equivalent to D_E(c)=λ_h^E(x_E). The brace diagonal D_E(c)=(λ_c^E)^{-1}(c) is bijective, so c and g are uniquely determined. Thus U is a table of the kind used in expanded manuscript §§2–3.

The map u:U→E is a table morphism, as

$$u(L_{(g,x)}(h,y))=\lambda_{u(g,x)\circ h}^E(y_E)=\lambda_{u(g,x)}^E(u(h,y));$$

inverse rows and inverse diagonals are preserved by uniqueness. It extends to a brace homomorphism q:A(U)→E from its table brace, onto since u(1,x)=x_E generate E. Here 1 is the circle identity in E. The lambda action of the circle group of A(U) on U is precisely left shift of the first coordinate by q(a) for a∈A(U), as is checked on the common free basis and then on circle words. This is a faithful action of E on U because X is nonempty, so ker λ=ker q. Since E∈RN_{n−1}, q(A(U)^{(n)})=0 and A(U)^{(n)}⊆ker λ; hence A(U)^{(n+1)}=0. Consequently A(U)∈RN_n.

By relative freeness the map x↦(1,x) extends to a brace map B_n→A(U). Its composite with q agrees with η after the canonical projection B_n→B_{n−1}, since both extend the same generator map to E. Thus each basis letter λ_g(x) of S_n maps to (η(g),x) in the additive free basis U of A(U). The chosen η separates the finite support, so the reduced word w has nonzero image w'∈F(U).

Put H=(A(U),+)=F(U) and J=ker q. This is an additive normal subgroup of p-power index, and it equals the kernel of the lambda action under the identification of the underlying set of A(U) with H. Ordinary free groups are residually finite p-groups: choose a normal subgroup M of H of p-power index with w'∉M. Let K be the intersection of all normal subgroups of H of p-power index at most max([H:J],[H:M]). Since H has finite rank, there are finitely many such subgroups. The set is invariant under automorphisms, so K is characteristic; the quotient H/K embeds into a finite product of finite p-groups, and thus is a finite p-group. Also K⊆J and K⊆M. The [expanded manuscript Lemma 4.1](revisions/2026-12-28/free-braces-and-YBE.pdf), the quotient-of-a-table-brace lemma, now supplies the brace quotient A(U)/K. Its cardinality is a power of p, its right-nilpotency class is at most n, and it separates w. This completes the induction.

One can also modify the actual proof of JLP Theorem 5.4 directly: use the p-power-index ideal at its relative-separation step and intersect normal subgroups of p-power index in the final finite-rank free additive group. This is closely related to their proof, and should be attributed as such.

## Consequences

By [residual right nilpotence](RESIDUAL-RIGHT-NILPOTENCE-2026-12-28.md), a nonzero element of an unrestricted free brace survives in some B_n; the theorem just proved then separates it in a finite right-nilpotent brace of p-power cardinality.

For unrestricted free solutions use the decomposition T≅p(T)×C_∞ (with p(T) here denoting the image of the canonical map in the manuscript, not the fixed prime). Unequal images in the free brace are separated by an associated solution of a finite right-nilpotent brace of p-power cardinality. Equal brace images and distinct integer coordinates are separated by the cyclic shift C_{p^k} for sufficiently large k. All these solutions are right-nilpotent of finite class by JLP Lemma 3.22 and the shift's trivial left action. They have p-power cardinality. Every failed identity is therefore witnessed within that restricted finite family, which proves the variety assertion. The class and the exponent k are allowed to vary. By the same argument inside RNS_n, the bounded-class variety is generated by its own finite right-nilpotent solutions of p-power cardinality.

There is a further consequence in the ordinary (two-sided retraction) sense of multipermutation solutions. The additive group of each separating finite brace is a p-group, hence nilpotent. By Cédó–Smoktunowicz–Vendramin, [Skew left braces of nilpotent type, Theorem 2.20](https://doi.org/10.1112/plms.12209), right nilpotence together with additive-group nilpotence implies finite socle length. Cédó–Jespers–Kubat–Van Antwerpen–Verwimp, [arXiv:2011.01724, Remark 4.4](https://arxiv.org/pdf/2011.01724#page=28), identify iterated retractions of the associated brace solution with the successive socle quotients. Thus the associated solutions used above are ordinary multipermutation solutions. The cyclic shift has constant left and right translations (identity and successor, respectively), so its first ordinary retraction is a singleton. In particular, **for every fixed prime p, finite ordinary multipermutation solutions of p-power cardinality generate the full variety of bijective nondegenerate solutions**. This deduction uses the two cited retraction and socle results; it does not equate right-nilpotency with ordinary multipermutation in general. No novelty claim beyond the explicit proof candidate is made.
