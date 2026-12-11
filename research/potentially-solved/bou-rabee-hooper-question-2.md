# Bou-Rabee–Hooper, Question 2 — counterexamples with intrinsic primitive torsion

**Status:** full negative answers to all four universal intrinsic assertions (finite, virtually nilpotent, virtually solvable, finitely presented), even in their residually finite versions. Witnesses exist at rank 2 and a common bound 120, with smaller bounds for three of the assertions. Not a classification for each prescribed pair \((r,k)\). No independent review, formal certification or historical-priority claim.

**Original source:** K. Bou-Rabee and W. P. Hooper, *The Extrinsic Primitive Torsion Problem*, Algebraic & Geometric Topology 20 (2020), 3329–3376, [journal PDF, pp. 3329, 3331, Questions 1 and 2](https://msp.org/agt/2020/20-7/agt-v20-n7-p03-p.pdf), [arXiv:1708.02093](https://arxiv.org/abs/1708.02093). Here primitive in a group of rank \(r\) means belonging to some generating set of size \(r\), not merely being the image of a primitive word in a previously fixed free presentation. Question 2 asks which of the four assertions from Question 1 hold under this intrinsic condition, including for residually finite groups.

## 1. Rank-preserving quotients and an infinite intrinsic seed at exponent bound 4

If \(G\to P\) is onto and both groups have rank \(r<\infty\), every primitive element of \(G\) maps to a primitive element of \(P\): the image of a minimal generating \(r\)-tuple generates \(P\), and cannot have a redundant entry. In particular its image is nonidentity if \(r\ge2\).

Let \(Q_8=\{\pm1,\pm i,\pm j,\pm k\}\) act by left multiplication on the integral quaternion lattice \(A=\mathbb Z\{1,i,j,k\}\). In the semidirect product \(A\rtimes Q_8\), define
\[
x=(1,i),\qquad y=(0,j),\qquad \Gamma=\langle x,y\rangle .
\]
The product is \((v,q)(w,t)=(v+qw,qt)\). Both \(x,y\) have order four, and
\[
x^2y^{-2}=(1+i,1)
\]
is an infinite-order translation. Hence \(\Gamma\) is infinite. Its rank is exactly two, since its displayed generators project to generators \(i,j\) of the noncyclic group \(Q_8\).

For every \(q\ne1\) in \(Q_8\),
\[
q^4=1,\qquad 1+q+q^2+q^3=0
\]
as quaternion operators on \(A\) (for \(q=-1\) use the alternating sum; otherwise \(q^2=-1\)). Thus every \((v,q)\) with \(q\ne1\) has fourth power 1. Any primitive element of \(\Gamma\) has nonidentity projection to \(Q_8\) by rank preservation. Consequently every intrinsic primitive element of \(\Gamma\) has order dividing four.

Residual finiteness follows directly by reduction of the lattice coordinates modulo positive integers, preserving the \(Q_8\) coordinate. A nonidentity element with trivial quaternion coordinate has nonzero integral translation coordinates and is separated by some such reduction. This supplies a negative answer to the intrinsic finiteness assertion, already at \((r,k)=(2,4)\), even with residual finiteness.

For later use let \(\Gamma_n\) denote the image of \(\Gamma\) in \((A/nA)\rtimes Q_8\), \(n\ge2\), with generators \(x_n,y_n\). Each maps onto \(Q_8\), each generator has order four, and
\[
\langle x_n\rangle\cap\langle y_n\rangle=\{1\}.
\]
Indeed their nonidentity images in \(Q_8\) intersect only at \(-1\), where the two potential elements \(x_n^2,y_n^2\) differ by the nonzero translation \(1+i\bmod n\). Also \(x_n^2y_n^{-2}\) has order \(n\), so \(|\Gamma_n|\ge n\) tends to infinity. Every element of \(\Gamma_n\) over a nonidentity quaternion coordinate has fourth power 1.

## 2. Non-finite-presentability and non-virtual-nilpotence at bound 8

Apply the rank-preserving wreath-product construction from [Question 1(d)](bou-rabee-hooper-question-1d.md) to this intrinsic seed, with \(m=2\):
\[
H=\langle(\delta_1,x),(0,y)\rangle\le C_2\wr\Gamma.
\]
It projects onto \(\Gamma\) and has rank exactly two. Each intrinsic primitive element of \(H\) projects to an intrinsic primitive element of \(\Gamma\), so its fourth power lies in the lamp group of exponent two. Its eighth power is therefore 1. The proof in the linked note applies verbatim: the subgroup has infinite projection and nontrivial intersection with the base, is residually finite by finite quotient pushforwards, and is not finitely presented by the graph-product truncation argument (or Genevois–Tessera's theorem). A finitely generated virtually nilpotent group is finitely presented, hence \(H\) is not virtually nilpotent either.

This gives negative answers to the intrinsic virtual-nilpotence and finite-presentability assertions at \((2,8)\), even with residual finiteness. This group is virtually solvable, so a separate construction is needed for the remaining assertion.

## 3. Residually finite and non-virtually-solvable at bound 120

Take the finite nonabelian simple group \(J=A_5\), of exponent 30. Choose noncommuting generators \(u=(1\,2\,3)\), \(v=(1\,2\,3\,4\,5)\); these generate \(A_5\), since a subgroup containing elements of orders 3 and 5 has order divisible by 15, and neither order 15 (necessarily cyclic) nor order 30 (index two) occurs in \(A_5\).

For each \(n\ge2\) form the **finite** wreath product
\[
W_n=J^{\Gamma_n}\rtimes\Gamma_n .
\]
For \(c\in J\) write \(\delta_g(c)\) for the function with value \(c\) at \(g\) and identity elsewhere, and use the left regular shift of the top group. Put
\[
a_n=(\delta_1(u),x_n),\qquad b_n=(\delta_1(v),y_n).
\]

**Lemma.** The pair \(a_n,b_n\) generates the entire \(W_n\).

**Proof.** Their projection generates \(\Gamma_n\). Their fourth powers belong to the base: \(a_n^4\) has value \(u\) at every point of \(\langle x_n\rangle\) and identity elsewhere, while \(b_n^4\) has value \(v\) at every point of \(\langle y_n\rangle\) and identity elsewhere. The supports intersect exactly at the identity by Section 1. Their commutator is therefore a single lamp at the identity with nonidentity value \([u,v]\) (either commutator convention works). Conjugating this lamp by \(a_n^4,b_n^4\) and their inverses acts on its value by \(u,v\) and their inverses without changing its support. Since these generate \(J\), the subgroup contains the normal closure in \(J\) of \([u,v]\) at the identity lamp; simplicity makes it all of \(J\). Conjugating this whole lamp subgroup by words in \(a_n,b_n\) moves it to every position of \(\Gamma_n\) (any additional inner automorphism on the value preserves the entire \(J\)). Thus every coordinate factor, and therefore the whole finite direct product \(J^{\Gamma_n}\), is in the subgroup. Surjectivity onto the top finishes the proof.

Now define the diagonal two-generator group
\[
L=\left\langle a=(a_n)_{n\ge2},\ b=(b_n)_{n\ge2}\right\rangle
\le\prod_{n\ge2} W_n.
\]
It is residually finite by coordinate projection. It surjects onto every \(W_n\) by the lemma. The compositions of coordinate projections with \(W_n\to\Gamma_n\to Q_8\) agree on the two generators and hence define a single common epimorphism \(L\to Q_8\). In particular \(L\) has rank exactly two.

Let \(g\in L\) be any intrinsic primitive element. Its image in \(Q_8\) is nonidentity, because it belongs to a generating pair of \(L\). Thus in every coordinate, the projection of \(g_n\) to \(\Gamma_n\) has fourth power 1. It follows that \(g_n^4\in J^{\Gamma_n}\), so
\[
g_n^{120}=1\quad\text{for all }n,\qquad g^{120}=1.
\]
No assumption on lifting generating pairs to primitive words of a free group is used.

Suppose \(L\) were virtually solvable. It would have a normal solvable subgroup \(N\) of finite index \(D\) (take the finite-index core of a solvable subgroup). Its image \(N_n\) in every \(W_n\) is normal and solvable, of index at most \(D\). The intersection \(N_n\cap J^{\Gamma_n}\) is a solvable normal subgroup of the finite direct product of nonabelian simple groups. It is trivial: its projection to each simple factor is normal and solvable, hence trivial. Therefore the base embeds in \(W_n/N_n\) and
\[
D\ \ge\ [W_n:N_n]\ \ge\ |J|^{|\Gamma_n|}=60^{|\Gamma_n|}.
\]
The right hand side tends to infinity. This is a contradiction. Hence \(L\) is not virtually solvable.

This proves a negative answer to the intrinsic virtual-solvability assertion at \((2,120)\), even with residual finiteness. The use of a diagonal subgroup of **finite** wreath products is essential here: an infinite restricted wreath product with nonabelian lamp group need not be residually finite, so that shortcut would not establish the result.

## 4. Conclusion and scope

| Universal assertion in Question 2 | Rank | Primitive-order bound | Residually finite witness |
|---|---:|---:|---|
| Necessarily finite | 2 | 4 | \(\Gamma\) |
| Necessarily virtually nilpotent | 2 | 8 | \(H\) |
| Necessarily virtually solvable | 2 | 120 | \(L\) |
| Necessarily finitely presented | 2 | 8 | \(H\) |

All four assertions are false in general, also for residually finite groups. All displayed bounds divide 120, so the four negative answers hold even at the common parameter pair \((r,k)=(2,120)\), not necessarily with a single witness. The same holds for any multiple of 120. This does not classify the answers for every pair \((r,k)\); in particular no new statement about the intrinsic bound \(k=5\) is made. It also does not settle finite presentability of the universal extrinsic quotient \(F_2/P_k\).

The rank-preserving quotient device, quaternion action and diagonal finite-wreath construction give the intrinsic argument independently of the C-137 Burau representation. The abelian-wreath non-finite-presentability argument is reused from our [Question 1(d) note](bou-rabee-hooper-question-1d.md), where prior wreath-product theory is credited. A targeted search for earlier exact intrinsic counterexamples did not identify this full construction; the literature audit is not exhaustive and no first-solution claim is made. AI-assisted research, 12 December 2026.
