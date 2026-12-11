# Residual finiteness of free skew braces

Research note Q-21. Draft for mathematical review (12 December 2026).

**Abstract.** We give an argument that the free skew left brace on any set is residually finite, without a right-nilpotency assumption. The proof uses a freely completed permutation table, a bijective cocycle between free groups, and finite quotients of regular subgroups of holomorphs.

## 1. Statement and conventions

Jespers, Letourmy, Properzi, Trombetti and Van Antwerpen ask whether a free skew brace is residually finite in the introduction to *Free Skew Braces and Free Solutions of the Yang--Baxter Equation* (arXiv:2606.27056). Their Theorem 5.4 concerns the right-nilpotent variety.

**Theorem.** For every set $X$, the free skew left brace $F_{\mathrm{SB}}(X)$ is residually finite: for any distinct elements there is a homomorphism to a finite skew left brace separating them.

Write the additive group of a skew left brace multiplicatively, with product $ab$, inverse $a^{-1}$ and identity $1$. Write its second group operation as $a\circ b$ and its inverse as $a^{\circ-1}$. The maps $\lambda_a(b)=a^{-1}(a\circ b)$ are additive automorphisms, and $a\mapsto\lambda_a$ is a homomorphism from the circle group.

For $X=\varnothing$ the free brace is trivial. Assume henceforth that $X$ is nonempty.

## 2. Free permutation tables

A table on a set $S$ is a family of permutations $L_s:S\to S$ such that $D:S\to S$, defined by $D(s)=L_s^{-1}(s)$, is a permutation. A morphism preserves $L_s(t)$, $L_s^{-1}(t)$ and $D^{-1}(t)$ (and therefore $D$).

**Lemma 1 (free table).** A free table $S$ on $X$ exists. Every finite collection of symbols of $S$ has a finite collection of defining histories.

**Proof.** Start with $X$ and an empty partial table $T(s,t)$. Maintain partial injectivity of each row and require the entries $T(s,t)=s$ to form a partial matching of rows to columns. At each stage, take a snapshot of the symbols already present and perform the following three types of requests on snapshot symbols, skipping any already satisfied request.

1. For an undefined $T(s,t)$, introduce a fresh symbol $u$ and set $T(s,t)=u$.
2. If $u$ is absent from row $s$, introduce a fresh symbol $t$ and set $T(s,t)=u$.
3. If column $t$ has no diagonal witness $T(s,t)=s$, introduce a fresh row symbol $s$ and set $T(s,t)=s$.

Use distinct fresh symbols for distinct requests, also for infinite snapshots. The first operation creates no diagonal witness; the second uses a fresh column and creates a witness only when $u=s$; the third uses a fresh row and an unmatched column. Consequently both invariants persist. At the union of all finite stages every row is a total permutation and every column has exactly one diagonal witness. This yields the required table.

Given a map from $X$ to a target table, the image of each fresh symbol is forced, respectively, by $L_s(t)$, $L_s^{-1}(u)$ or $D^{-1}(t)$ evaluated on previously assigned images. Induction on the stages produces a unique morphism, since every assigned entry is preserved. No injectivity in the target is required. Each symbol has a finite dependency history, obtained recursively from its one defining request. This proves the lemma.

## 3. From a table to a free skew brace

**Lemma 2 (table brace and freeness).** For any table $S$, there is a skew left brace $A(S)$ whose two groups are ordinary free groups on the same set $S$. For the free table of Lemma 1, $A(S)$ is the free skew brace on $X$.

**Proof.** Let $H=F_+(S)$ and $G=F_\circ(S)$ be ordinary free groups. Define $\Lambda:G\to\operatorname{Aut}(H)$ by letting $\Lambda_s$ permute the basis of $H$ via $L_s$. There is a unique cocycle $\pi:G\to H$ satisfying

$$
\pi(s)=s,\qquad \pi(gh)=\pi(g)\Lambda_g(\pi(h)).
$$

Indeed, the map $s\mapsto(s,\Lambda_s)$ extends from the free generators to the semidirect product $H\rtimes\operatorname{Aut}(H)$; its first component is $\pi$. In particular $\pi(s^{-1})=D(s)^{-1}$.

We prove bijectivity using the two Cayley trees with respect to the displayed free bases. At the vertex $g$, the positive edge to $gs$ maps to the positive edge at $\pi(g)$ labelled $\Lambda_g(s)$, and the negative edge to $gs^{-1}$ maps to the negative edge labelled $\Lambda_g(D(s))^{-1}$. Since $\Lambda_g$ permutes the basis and $D$ is bijective, this is a bijection on oriented edges incident to every vertex. Each reduced path in the target tree from the identity lifts uniquely to a path from the identity. Conversely a nonempty reduced path in the source cannot acquire a backtrack under a locally injective edge map. A nonempty reduced path in a tree cannot return to its starting point. Thus $\pi$ is bijective.

Transport multiplication from $G$ to $H$ by

$$
a\circ b=a\Lambda_{\pi^{-1}(a)}(b).
$$

The cocycle identity makes this the transported group law; the automorphism property of $\Lambda$ gives $a\circ(bc)=(a\circ b)a^{-1}(a\circ c)$. Hence $A(S)$ is a skew left brace and $\lambda_a=\Lambda_{\pi^{-1}(a)}$. Both bases are the same subset because $\pi$ fixes $S$.

Now suppose $S$ is free on $X$. For any skew brace $E$, its underlying set is a table with $L_e=\lambda_e$. In fact

$$
D(e)=\lambda_e^{-1}(e)=(e^{\circ-1})^{-1},
\qquad D^{-1}(e)=(e^{-1})^{\circ-1}.
$$

These identities follow from the inverse identity $\lambda_e(e^{\circ-1})=e^{-1}$. Given a map $X\to E$, extend it to a table morphism $f:S\to E$. Extend $f$ to group maps $h:H\to(E,\cdot)$ and $k:G\to(E,\circ)$. Preservation of the table action on basis elements implies

$$
h\Lambda_g=\lambda_{k(g)}h
$$

for all $g\in G$, first for generators and then for products and inverses. The maps $h\pi$ and $k$, viewed as functions to the additive group of $E$, satisfy the same cocycle identity with action $\lambda_{k(g)}$ and agree on the free basis; hence they agree on all of $G$. Consequently $h$ respects the transported circle law. It is the unique brace homomorphism extending the original map: every symbol of $S$ is forced by the table operations, which are brace terms, and $H$ is generated by $S$. This proves freeness.

The same argument shows that any morphism of tables induces a homomorphism of their table braces, whether or not the source table is free.

## 4. Finite table completion

**Lemma 3.** A finite partial table on a finite set $U$, with injective partial rows and a partial matching of diagonal witnesses, embeds in a finite total table.

**Proof.** For every old row $s$ without a diagonal witness, add one distinct fresh symbol $t_s$ and prescribe $T(s,t_s)=s$. Regard the fresh symbols as both rows and columns. All old rows are now matched to distinct columns. The number of unmatched columns equals the number of fresh rows, so match those rows bijectively to the unmatched columns, putting the row label in its matched position.

In each row, pair the remaining unassigned inputs bijectively with the remaining unused outputs. This is possible by partial injectivity on a finite set. Every row already contains its own label as an output, so no additional diagonal witness can be introduced. The completed table has all original symbols distinct and all original entries unchanged.

**Corollary.** Any finite set of distinct symbols of the free table on $X$ can be separated simultaneously by a morphism to a finite table.

**Proof.** Include their finite defining histories in a partial table, and apply Lemma 3. Assign each initial generator occurring in the histories to its embedded symbol and all other initial generators to any element of the completed table. Freeness extends this assignment, and induction along the histories shows that each selected symbol maps to its prescribed distinct value. If the selected set is empty there is nothing to separate.

## 5. Residual finiteness for the brace of a finite table

**Lemma 4.** If $U$ is a finite total table, then $A(U)$ is residually finite.

**Proof.** Write $H=F_+(U)$ and $G=F_\circ(U)$, with $\pi,\Lambda$ as in Lemma 2. Let $P=\Lambda(G)$, a finite permutation group, and $N=\ker\Lambda$. The subset $J=\pi(N)$ is an additive subgroup because $\pi|_N$ is a group homomorphism. Also $\pi(Ng)=J\pi(g)$, so $[H:J]=[G:N]$ is finite.

Given $1\ne w\in H$, ordinary free-group residual finiteness provides a finite-index normal subgroup $M$ with $w\notin M$. The subgroup $M\cap J$ has finite index $d$. Since $H$ is finitely generated, it has only finitely many subgroups of index at most $d$. Their intersection $K$ is characteristic, has finite index, lies in $J$ and excludes $w$.

The cocycle realizes the circle group as the regular subgroup

$$
\Gamma=\{(\pi(g),\Lambda_g):g\in G\}\le H\rtimes P.
$$

Because $K$ is characteristic, project to $(H/K)\rtimes P$. The image of $\Gamma$ acts transitively on $H/K$ by bijectivity of $\pi$. If an element of this image fixes the identity coset, it has a representative $(\pi(g),\Lambda_g)$ with $\pi(g)\in K\subseteq J$. Bijectivity of $\pi$ then implies $g\in N$, so $\Lambda_g=1$. The projected element is therefore the identity. The projected group acts regularly.

For each $aK\in H/K$, regularity gives a unique projected pair $(aK,p)$; define the circle product with $bK$ by $(aK)p(bK)$. This is the group law transported from the regular subgroup and satisfies the skew brace identity. Projection $H\to H/K$ preserves both laws by the construction. The resulting brace is finite and separates $w$ from the identity because $w\notin K$.

## 6. Proof of the theorem and consequences

Let two elements of the free brace be unequal. Their additive difference is a nonidentity reduced word over finitely many basis symbols of the free table $S$, by Lemma 2. The corollary to Lemma 3 gives a morphism to a finite table preserving distinctness of those symbols. The induced brace homomorphism sends the word to a nonempty reduced word in the ordinary free additive group of the finite-table brace. Lemma 4 separates this word from the identity in a finite brace. Composing the homomorphisms separates the two original elements, proving the theorem.

**Corollary.** Finitely generated free skew braces are Hopfian, and finite skew braces determine all skew-brace identities.

Indeed, for a surjective endomorphism $f$ of a finitely generated residually finite brace, precomposition by $f$ is injective on the finite set of homomorphisms to each fixed finite brace, hence bijective. If $f(a)=f(b)$ with $a\ne b$, a separating map would factor through $f$, a contradiction. For the identity assertion, a failed identity is witnessed by two distinct term values in the free brace on the finitely many variables of the identity; their images in a finite separating brace still disagree.

## 7. Attribution and scope

The table signature is the diagonal left-regular magma signature used in the earlier work on free post-groups by Al-Kaabi, Ebrahimi-Fard and Manchon. The free-group construction and group-freeness ingredients should not be regarded as independent novelty claims. The residual-finiteness argument above is based on finite table completion and the regular finite quotient. The right-nilpotent theorem and the general Hopficity implication are prior work. This note addresses the unrestricted skew-brace question; it does not assert residual finiteness of arbitrary skew braces or of arbitrary YBE solutions. The separate strong-biquandle extension in Q-21 is not needed here.

This is a research draft, not an independently reviewed theorem or a certified priority claim.

## References and provenance

- Jespers, Letourmy, Properzi, Trombetti and Van Antwerpen, *Free Skew Braces and Free Solutions of the Yang--Baxter Equation*, arXiv:2606.27056v2 (2026): https://arxiv.org/abs/2606.27056v2
- Al-Kaabi, Ebrahimi-Fard and Manchon, *Free post-groups*: https://arxiv.org/abs/2306.08284
- Original construction: https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7162222897
- Residual-finiteness proof: https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7163368017
