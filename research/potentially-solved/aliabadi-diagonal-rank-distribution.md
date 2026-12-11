# Aliabadi v1, Question 3 — binary diagonal rank distributions

Audit date: 12 December 2026. **Related external application, not counted as a new solved open problem.** Both U-20261212-471 and U-20261212-477 retain their existing novelty classifications.

## Scope of the question and chronology

[Mohsen Aliabadi, arXiv:2605.11056v1, §7(3)](https://arxiv.org/html/2605.11056v1#S7), 11 May 2026, asks whether the loop-toggling formula can yield sharp distributional results for the rank of A(G)+D as D ranges over the binary diagonals. The [v4 text](https://arxiv.org/html/2605.11056v4), 11 November 2026, removes the concluding questions section; removal alone does not establish a resolution. The question is a research direction, not a precisely quantified conjecture.

Hatzl–Wagner, *Combinatorial properties of a general domination problem with parity constraints*, Discrete Mathematics 308 (2008), 6355–6367, Remark 3 ([author's preprint](https://math.sun.ac.za/swagner/genparity.pdf), [indexed text](https://www.academia.edu/106947055/Combinatorial_properties_of_a_general_domination_problem_with_parity_constraints)), already define S_G(x)=sum_D x^rank(A+D). Thus S_G(x)=2^n x^n F_A(1/x). They also study special graph classes and algorithms. Neither the distribution polynomial nor its derivative at 1 is new.

A further close prior-art lead is [Recurrence and coefficient inequality for the partial Petrial polynomial of graphs, arXiv:2606.03166](https://arxiv.org/abs/2606.03166), June 2026. The [indexed summary](https://pith.science/paper/2606.03166) and [secondary review](https://www.themoonlight.io/fr/review/recurrence-and-coefficient-inequality-for-the-partial-petrial-polynomial-of-graphs) describe the same diagonal-rank polynomial and a three-term elimination recurrence for arbitrary edges. Primary full text could not be retrieved in this pass; treat this as substantial prior-art evidence, not a complete theorem-by-theorem comparison.

## 1. Fourier transfer from U-20261212-471

Let V=Sym_n(F2), Q=Quad_n(F2), and pair q=sum_i a_i x_i^2 + sum_(i<j) p_ij x_i x_j with M by <q,M>=sum_i a_i M_ii+sum_(i<j) p_ij M_ij. This is the coordinate duality, not the trace pairing of two symmetric matrices (which degenerates in characteristic two). Let f_z(M)=z^nul(M) and fhat_z(q)=2^(-n(n+1)/2) sum_M (-1)^<q,M> f_z(M). Fourier inversion followed by uniform diagonal averaging kills exactly the characters with some a_i nonzero. Thus, for A alternating,

F_A(z)=E_D z^nul(A+D)=sum_(P in Alt_n) (-1)^(sum_(i<j) P_ij A_ij) fhat_z(q_P),

where q_P=sum_(i<j) P_ij x_i x_j. The coefficient [z^(n-r)] F_A(z) is the probability of rank r.

[U-20261212-471, checkpoint J](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7291761371) supplies explicit nonzero-polar-rank coefficients by rank and quadratic type, with the zero form given by the ordinary symmetric nullity distribution. The transfer is unconditional Fourier inversion; the use of the stated closed products depends on the source proof. It is not a complexity improvement over direct enumeration of 2^n diagonals.

Schmidt, [Quadratic and symmetric bilinear forms over finite fields and their association schemes](https://doi.org/10.5802/alco.88), 2020 (preprint 2018), gives eigenvalues as generalized Krawtchouk combinations. These eigenvalues already determine the rank-stratum Fourier coefficients and therefore the generating polynomial above. The possible novelty of the compact product factorization is distinct from the computability of the coefficients; a detailed identity comparison remains necessary.

## 2. Sharp mean bound from U-20261212-477

[Checkpoint U](https://github.com/555tery/quandle-orbit-series/issues/102#issuecomment-7304682047) establishes E rank(A+D) >= n/2+sum_i (1-epsilon_i 2^(-n_i)), where n_i are connected component orders and epsilon_i is 1 if that component has an odd-degree vertex and 2 otherwise. Equality holds exactly for disjoint unions of cliques. The source proof uses C=(A+D)^2+(A+D), the complementary diagonal identity, and cut-rank equality conditions. This is a genuine sharp distributional statistic with exact equality classification, not the full distribution and not a solution of the original random-embedding conjecture. The two linked source arguments were retrieved, but not independently refereed or formally verified here.

## 3. Direct diagonal-elimination recurrence (additional elementary derivation; no priority claim)

For an isolated vertex v, F_G(z)=(1+z)F_(G-v)(z)/2. Otherwise choose a neighbor w of v. Write a=A[R,v], b=A[R,w], C=A[R,R] with R=V(G) minus {v,w}. Let H_j have adjacency the off-diagonal part of C+j aa^T+ab^T+ba^T, for j=0,1. Let G*v denote local complementation at v. Then

F_G(z)= (1/2) F_(G*v-v)(z)+(1/4) F_(H_0)(z)+(1/4) F_(H_1)(z).

Proof: condition on d_v. If d_v=1, eliminating the invertible 1-by-1 block adds the outer product of the neighbor vector to the remaining matrix; the new diagonal remains uniform, and nullity equals that of the Schur complement. If d_v=0, condition also on d_w=j and eliminate the invertible block [[0,1],[1,j]] with inverse [[j,1],[1,0]]. The Schur complement is C+diag(d_R)+j aa^T+ab^T+ba^T. Its diagonal again remains uniform. Nullity is preserved in each branch, giving the displayed recurrence, with F_empty=1. This is closely related to the June 2026 prior-art lead and is not asserted new.

## 4. Separate observation on v1 Question 4

For the indexed family S_d={x:(A+diag d)x=d}, the entire labelled graph is determined: for i != j, the j-th coordinate of d equals A_ji whenever e_i belongs to S_d. For each i there exist exactly two d with e_i in S_d, since the equations force d_j=A_ji for j!=i and leave d_i free. Thus the indexed incidence relation alone recovers every adjacency entry. This does not claim reconstruction from the unindexed collection, or settle all information-theoretic interpretations of Question 4. Elementary observation, no priority claim.

## Disposition

Record as a related application with explicit prior-art caveats; do not increment the solved-external-problem count. The mean-bound novelty and the product identities require separate audits. No claim that removal of §7 establishes closure, no independent certification, and no claim that the Fourier method solves the method-specific wording of Question 3.
