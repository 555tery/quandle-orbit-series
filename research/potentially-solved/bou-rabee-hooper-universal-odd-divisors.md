# Primitive Burnside groups: non-finite-presentability for multiples of 5, 7 and 9

**Status (12 December 2026):** complete computer-assisted proof candidate for \(k=dm\), \(d\in\{5,7,9\}\), \(m\ge2\). The infinite quantifier over \(m\) and path lengths follows analytically from finite exact certificates. The conjecture for every \(k\ge6\) remains open here. Independent review, priority and formal verification remain outstanding.

**Sources:** Bou-Rabee–Hooper, [*The Extrinsic Primitive Torsion Problem*, arXiv:1708.02093v3](https://arxiv.org/abs/1708.02093), table on p. 2 and Theorem 3.18, eqs. (9), (23), (24). Dlugie, [*Braid groups and Burnside groups*, arXiv:2607.13316v1](https://arxiv.org/abs/2607.13316), Theorem 1.2, identifies \(F_2/P_k\) with the kernel of the split truncated braid-group projection. Its full text was checked through [ResearchGate](https://www.researchgate.net/publication/410158939_Braid_groups_and_Burnside_groups); it gives no finite-presentability conclusion for this kernel. We use the graph-product obstruction from [the preceding multiples-of-four proof](bou-rabee-hooper-universal-multiples-of-four.md).

## 1. Marked affine seed

Fix an odd \(d\ge5\), and put \(z=e^{2\pi i/d}\), \(A=\operatorname{diag}(1,z,\ldots,z^{d-1})\), \(B e_i=e_{i-1\bmod d}\), with indices \(i=0,\ldots,d-1\). Put \(v=e_1-e_{d-2}\), and define affine transformations
\[
x=(0,A),\quad y=(v,B),\quad \Gamma=\langle x,y\rangle\le \mathbb Z[z]^d\rtimes\langle A,B\rangle.
\]
These are the first-column affine part of the representation in Bou-Rabee–Hooper, Theorem 3.18. That theorem kills \(P_d\) in the full block representation; keeping the first translation column is a homomorphism, so every primitive word has \(d\)-th power one in \(\Gamma\). In particular \(x^d=y^d=1\). The linear parts are monomial matrices uniquely indexed by
\[
(a,b,c)\in(\mathbb Z/d)^3,\quad A^aB^b z^c,
\]
because \(BA=zAB\). The affine product is \((u,M)(w,N)=(u+Mw,MN)\).

## 2. Primitive sequence and graph-product criterion

For \(m\ge2\) take the abelian lamp wreath product \(C_m\wr\Gamma\), with marked generators \((0,x),(1,y)\), where the lamp at the identity is the unit of \((\mathbb Z/m)[\Gamma]\). Every primitive word has \(dm\)-th power one.

Define a sequence of bases of the ordinary free group:
\[
a_0=a,\quad b_0=b,\qquad
a_{t+1}=b_t^d a_t,\quad b_{t+1}=a_{t+1}^d b_t.
\]
Every update consists of two elementary Nielsen transformations. The marked top images remain \(x,y\). Let \(N_x=\sum_{i=0}^{d-1}x^i,\ N_y=\sum_{j=0}^{d-1}y^j,\ M=N_xN_y\). The lamp recursion, first over the integral group ring then reduced modulo \(m\), gives
\[
b_t^d\text{ has lamp }h_t=N_y p_t(M),\quad
p_0(T)=1,\quad p_{t+1}(T)=p_t(T)+T\sum_{s=0}^{t}p_s(T).
\]
In particular \(p_t\) is monic of degree \(t\), and \(y h_t=h_t\).

For completeness the criterion is as follows. Suppose the support of these lamps over \(\mathbb Z/m\) has unbounded diameter in the left-invariant word metric on \(\Gamma\). For any finite family of primitive \(dm\)-th-power relators choose \(R\) so large that all lamp indices occurring in the expansion of each of those relators are pairwise within distance \(R\). Replace the abelian base by the graph product of copies of \(C_m\) indexed by \(\Gamma\), imposing commutation only between vertices at distance at most \(R\), and form its semidirect product with \(\Gamma\) acting by left translation. Every chosen relator still holds: its base word lies in a commuting clique, and all its lamp exponents vanish modulo \(m\). But some \(b_t^d\) has two nonzero coordinates at distance \(>R\). Retraction of the graph product to the free product of the two corresponding cyclic factors shows that this element has infinite order, since its abelianization has both coordinates nonzero and finite-order elements are conjugate into a single factor. Hence \(b_t^{dm}\ne1\). No finite family of the defining primitive-power relators can normally generate \(P_{dm}\). Finite presentability would imply such a finite family by Tietze transformations and the definition of normal closure, giving a contradiction.

## 3. Exact certificate for a coefficient equal to one

Let \(\ell:\mathbb Z[z]^d\to\mathbb Z\) be an additive linear functional, specified by integer weights \(L_{ir}=\ell(e_i z^r)\), \(0\le r<\varphi(d)\). Require
\[
\sum_{i=0}^{d-1}L_{ir}=0\quad\text{for all }r.
\]
Then \(\sum_{j=0}^{d-1}\ell(B^j w)=0\) for any translation vector \(w\).

Consider the monomials of \(N_y M^t\):
\[
y^{j_0}x^{i_1}y^{j_1}\cdots x^{i_t}y^{j_t},\qquad 0\le i_s,j_s<d.
\]
Use a finite directed multigraph with \(d^3\) states \((a,b,c)\) recording linear parts. The initial state \((0,j_0,0)\) has weight \(\ell(v_{j_0})\), where \(v_j=\sum_{s=0}^{j-1}B^s v\). The edge for the next pair \((i,j)\) is
\[
(a,b,c)\longrightarrow(a+i,b+j,c+bi)\pmod d
\]
with weight
\[
\ell(A^{a+i}B^b z^{c+bi}v_j).
\]
This follows directly by multiplication of affine transformations; path weight equals \(\ell\) of the resulting translation. Different choices of exponent sequence count as different paths, even if they represent the same group element.

Let \(D_t(q)=(s_t(q),n_t(q))\), where \(s_t(q)\) is the maximum path weight at state \(q\) and \(n_t(q)\) counts paths achieving it, capped at two. Unreachable states are omitted. The update takes the maximum of all incoming predecessor weights plus edge weights and adds the capped counts of ties. It is an exact deterministic recurrence. It is also equivariant under adding a common integer to every score while retaining counts.

For each of \(d=5,7,9\) the [short independent integer verifier](primitive-power-maxplus-certificate.py) checks the following finite certificates, including the complete arrays for all states, not just the selected state:
\[
D_{t_0+p}(q)=(s_{t_0}(q)+g,n_{t_0}(q))\quad\text{for all }q,
\]
where \(g>0\). In addition it checks the selected state \(q_*\) has \(D_{t_0}(q_*)=(S,1)\); every earlier length has strictly smaller score at \(q_*\); and every phase \(t_0,\ldots,t_0+p-1\) has score strictly less than \(S+g\) at \(q_*\).

| d | states | edges | t0 | period p | gain g | selected q* | S |
|---:|---:|---:|---:|---:|---:|---|---:|
| 5 | 125 | 3125 | 14 | 4 | 251 | (2,1,2) | 915 |
| 7 | 343 | 16807 | 27 | 9 | 480 | (0,3,0) | 1487 |
| 9 | 729 | 59049 | 6 | 2 | 186 | (5,0,4) | 588 |

The weights \(L\) are explicitly embedded in the verifier. For \(d=5,7\) powers of \(z\) are reduced using \(1+z+\cdots+z^{d-1}=0\); for \(d=9\) using \(z^6+z^3+1=0\). No floating-point comparisons or probabilistic inference occur in the certificate. The finite states are determined by the monomial matrices above, with no quotient of translation coordinates except exact evaluation of \(\ell\).

By shift equivariance and induction, for all \(h\ge0\), \(D_{t_0+hp}(q_*)=(S+hg,1)\), and its score is strictly larger than all earlier scores at that state. Therefore at those lengths the unique maximal path represents an element \(\gamma_h\) whose coefficient in \(N_yM^{t_0+hp}\) is exactly one: any other path representing the same element would have the same linear state and weight. No lower power \(N_y M^s\), \(s<t_0+hp\), can contribute to \(\gamma_h\). Since \(p_t\) is monic, the coefficient of \(\gamma_h\) in \(h_t\) is exactly one in the integer group ring, and hence nonzero modulo every \(m\ge2\). This establishes an unbounded sequence of exact coefficients by a finite computation followed by induction.

## 4. Unbounded diameter, not just unbounded location

Write the translation vector of \(\gamma_h\) as \(w_h\), so \(\ell(w_h)=S+hg\to+\infty\). Since \(yh_t=h_t\), all the group elements \(y^j\gamma_h\) have the same coefficient one. Their translation parts are \(v_j+B^j w_h\). For each \(h\) choose a \(j\) with \(\ell(B^j w_h)\le0\), which exists by the zero-sum condition on the weights. Then
\[
\ell(w_h-(v_j+B^j w_h))\ge S+hg-\max_j|\ell(v_j)|.
\]
To turn this into a word-distance bound, regard \(\mathbb Z[z]^d\) as a lattice in \(\mathbb R^{d\varphi(d)}\) using its integral cyclotomic basis. The finite point group acts by a finite family of integral linear transformations. Every word of length \(n\) in \(x^{\pm1},y^{\pm1}\) has translation norm at most a constant times \(n\), since each accumulated linear part is from this finite group and generator translations are bounded. The translation of \(\gamma_h^{-1}y^j\gamma_h\) is a point-group transform of the difference displayed above, so its norm tends to infinity uniformly in the chosen \(j\). Thus the support diameter tends to infinity. This argument also works for \(d=9\), where using only one complex embedding would not justify an arbitrary integral functional.

Section 2 proves the promised result for every \(k=5m,7m,9m\) with \(m\ge2\).

## 5. Scope, verification, and remaining target

Combined with the earlier multiples-of-four theorem, the proven parameter families are \(k=dm\), \(d\in\{4,5,7,9\}\), \(m\ge2\). In particular \(10,14,15,18,21,25,27,35,49\) are covered. This is not a classification of all composite values, and does not resolve \(k=6\) or primes \(k\ge7\), nor \(k=9\). The finite-state certificate method is applicable to every odd affine seed in the original article, but existence of such a unique-record certificate for all odd \(d\ge5\) has not been proved. A general analytical construction of certificates, and a different method for prime exponents and \(k=6\), are the next targets.

The verifier was run independently with exact Python integer arithmetic for all three parameter sets on 12 December 2026. Finite periodicity is checked, not extrapolated from observations. The affine seed is entirely due to Bou-Rabee–Hooper, and the graph-product step uses the earlier note and classical wreath-product ideas. A full priority search for this combination is outstanding. No Lean certificate or independent specialist review. AI-assisted research.
