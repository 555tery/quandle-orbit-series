# Issue #70: full-source candidate register

[Parent issue](https://github.com/555tery/quandle-orbit-series/issues/70) · [Curated results index](../RESULTS_INDEX.md)

Snapshot: 2026-11-30. All 89 comment bodies returned by the all-pages API were scanned, in returned order. This machine-generated register is a triage aid, **not a semantic full-text review or a catalogue of established theorems**. Excerpts are literal, shortened at the indicated ellipsis; they may describe proposals, already known literature, rejected arguments, or superseded assertions. The heading context and original comment are required for interpretation. Explicit proof blocks and fenced code are not reproduced. The selection is heuristic and can miss implicit results; absence of an excerpt is not evidence of absence of a theorem. A direct link in the curated index does not imply all claims in that comment have been indexed.

## 1. Initial research log — 2026-11-27

[Comment 7211060963](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211060963) · 3296 UTF-16 code units · body checksum FNV-1a-32 `543aa44e` · direct curated source: no.

Sections: Elementary reduction to a single obstruction · Periodic route · Failed or incomplete routes · Next target

- ¶4: Candidate step: add a relation x w_i x^{-1} = a^k, choosing x and k to preserve the nontrivial commutator, together with whatever inductive hypotheses are necessary. **Existence of such choices along an infinite chain is not proved.** In particular, it would be incorrect to claim that every nonabelian two-generated quotient admits this step, or that classical C'(1/6) directly h […]
- ¶7: Consequently an infinite finitely generated exponent-p group with fewer than 2p−1 conjugacy classes suffices; Ivanov's theorem supplies exactly p. A nontrivial normal subgroup of a prime-exponent almost cyclic group must contain a generator of the distinguished cyclic subgroup and hence is the entire group. Finite almost cyclic groups are cyclic (a proper subgroup of a finite g […]
- ¶9: - Countable iterated HNN extensions can enforce conjugacy, but the strictly ascending union is not finitely generated. - A maximal normal subgroup avoiding [a,b] need not yield an almost cyclic quotient. For odd p, UT_3(F_p) is a two-generated nonabelian exponent-p quotient; every nontrivial normal subgroup contains its commutator subgroup, yet it is not almost cyclic. - Ordina […]
- ¶11: Audit the original graded construction and identify the weakest proved or provable survival lemma for [a,b], comparing it to the hyperbolic quotient construction of Minasyan–Osin–Witzel. A complete proof must justify the inductive transition and its invariants, not merely the direct-limit argument. No claim of novelty, complete new proof, or Lean verification at this stage.

## 2. Source audit: Guba's original Theorem 2 — 2026-11-27

[Comment 7211088878](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211088878) · 5046 UTF-16 code units · body checksum FNV-1a-32 `546e047a` · direct curated source: no.

Sections: 1. Actual construction and safe algebraic simplification · 2. An alternative survival argument via rank-one smoothness · 3. A concrete specialization of Lemma 30 · Next step

- ¶4: Guba's own specialization for Theorem 2 has no rank-1 relators and uses nonzero powers of a=a_1 as the distinguished words. At each rank i≥2 he selects the first bad nontrivial word C_i in a length-first order, and adds the cyclic shifts of a^{-k} X_i C_i^k X_i^{-1} for all nonzero integers k. In the group presentation, this family is equivalent to the single relation X_i C_i X […]
- ¶5: An existence proof may stop if no bad word remains. For any prefix for which the survival estimate holds, the terminal group then already solves the problem. If construction is infinite, the bad words form a strictly increasing sequence in a length-first order (good words remain good under quotients); any fixed word can have only finitely many predecessors, so eventually it is  […]
- ¶7: In Theorem 2 there are no rank-1 cells. Every long section of a rank-j cell (j≥2) has length at least |X_j|/T by the definition on p. 239. The parameter bounds in the paper include beta |X_j|/T > 6N|C_j|, with N large, hence beta |X_j|/T > 4. Therefore the freely reduced commutator word aba^{-1}b^{-1} would be a smooth boundary section of rank 1 in any minimal diagram with this […]
- ¶8: This is NOT a global removal of Lemma 23. The proof of Lemma 24(b) uses 20, 12, 4; the induction for those estimates has further dependencies. In particular, Lemma 4 and Lemma 21 use Lemma 40 in lower rank, and Lemma 21 explicitly uses Lemma 23 for a subdiagram. Lemma 22's periodic-section estimates use Lemma 38 in lower rank, and Lemma 23 uses Lemmas 20–22. The four-letter bou […]
- ¶10: The rank-1-free version asks: if x a^u x^{-1}=a^v with u,v nonzero, show x∈<a>. The geometric portion of Guba's proof of Lemma 30 on pp. 262–263 gives the following estimate: if a minimal four-sided diagram with opposite smooth rank-one power sides t_1,t_2 and opposite direct sides s_1,s_2 contains cells, then |t_1|+|t_2| < 3(|s_1|+|s_2|).
- ¶11: Take a shortest representative X of x, and replace u,v by nu,nv with n min(|u|,|v|)>4|X|. Use sides X, a^{nu}, X^{-1}, a^{-nv}. The a-power sides are smooth of rank 1: the long conjugating sections have no long pure-a run (1.13); the long period sections have runs shorter than |C_j|, as C_j is cyclically reduced and contains a b-letter, whereas beta times their length exceeds 6 […]
- ¶13: Specialize the rank induction itself, beginning with 20, 21 and 22 and identifying which uses of rank-1 cells and periodic estimates disappear. Do not claim a new short self-contained proof yet. The directly verified changes are simplifications of the final argument and a candidate shortened auxiliary proof using the published geometric estimate; the substantive graded cancella […]

## 3. Specialize the proof to precisely 8.8(a) — 2026-11-27

[Comment 7211115356](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211115356) · 4465 UTF-16 code units · body checksum FNV-1a-32 `0470babc` · direct curated source: no.

Sections: Scope · 1. Remove the rank-one divisible-group apparatus · 2. Replace the specialized Lemma 30 by a short application of Lemma 27 · 3. Simplify the torsion observation used in Lemma 38, without making torsion-freeness a target · 4. Remaining obstacle

- ¶4: Only existence of a finitely generated noncyclic group in which every element is conjugate to an integral power of a is required. Do not separately aim for divisibility, unique roots, simplicity, a prescribed number of conjugacy classes, continuum many examples, etc. Some structural properties may still be necessary as intermediate inductive lemmas.
- ¶6: Use R_1=empty and R_1^*={a^k:k nonzero}, as in Theorem 2. No words A_m (m>=1) or factorial relations need be defined. Properties 1.2, 1.5, 1.6 and 1.12 are vacuous. Property 1.1(a) reduces to: if an a-power has weighted length >=1, any subword of length > beta epsilon/2 contains a^{±10}, since 10lambda << beta epsilon/2. Property 1.3 is immediate for pure powers. For 1.4, a per […]
- ¶7: Every nonzero pure a-power is a smooth rank-one section in the specialized presentation: there are no rank-one cells; a long x-section cannot have a pure-a overlap of relative length beta by 1.9; a long c-section is periodic in C_j, which contains b^{±1}, so any pure-a subword has length <|C_j|, whereas beta times its length is >= beta |X_j|/T > |C_j|. This is the direct rank-o […]
- ¶9: Claim (at any fixed rank at which preceding diagram lemmas hold): if x a^u x^-1 = a^v, with uv nonzero, then x belongs to <a>.
- ¶10: Take a word X representing x and a positive integer n so large that 2|X| < mu n lambda (|u|+|v|). Take a minimal disc diagram with boundary p1 q1 p2 q2 labelled X a^{nu} X^-1 a^{-nv}. The two power sides q1,q2 are smooth of rank 1 by the preceding observation. Lemma 27 gives either a shared edge of q1 and q2^-1 or a cell with two disjoint contiguity subdiagrams to q1 and q2 who […]
- ¶11: This does not require the numerical perimeter estimate in the original Lemma 30 or its factorial-coordinate argument. It uses Lemma 27 (which Guba states before Lemma 30) and the established diagram estimates in their existing induction order. It does NOT remove their lower-rank dependencies.
- ¶13: For nontrivial z, choose a shortest word among those whose nonzero powers are conjugate to z. If it is not conjugate to a power of a, it is simple in the current rank by minimality. Consequently z is conjugate either to a nonzero power of a or a nonzero power of a simple word. A nonzero power of either representative is freely nontrivial and is a smooth boundary section (rank 1 […]
- ¶15: The original final proof of Theorem 2 already has the minimal outer target: eventual conjugacy and survival of [a,b]. The simultaneous induction cannot yet be collapsed to the final application of Lemma 23: Lemmas 4 and 21 use 40 at lower rank, and 22 uses 38. Need to specialize these internal estimates, not prove a stronger final theorem. No standalone shortened proof yet; no  […]

## 4. Independent algebraic route: classful subgroups and a limitation of congruence extension

[Comment 7211165531](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211165531) · 3644 UTF-16 code units · body checksum FNV-1a-32 `881f652f` · direct curated source: no.

Sections: Prime-order character criterion · Obstruction: no proper classful subgroup of a nonabelian finite-rank free group has ACEP · Literature check

- ¶2: A subgroup H of a group F is classful if every element of F is conjugate into H. Nonabelian finite-rank free groups have proper classful subgroups (see Kantor–Lubotzky–Shalev, *Invariable generation of infinite groups*, Corollary 2.3, and Minasyan, *Some examples of invariably generated groups*). In particular, for F=F(a,b), it suffices to find a proper classful H and N normal  […]
- ¶4: Fix a prime p and a classful H ≤ F. Suppose χ:H→C_p is a surjective homomorphism that does not extend to F. Set N=the normal closure in F of ker χ. If N≠F, then G=F/N solves 8.8(a). Indeed H has cyclic image of order dividing p, and the image cannot be trivial because H is classful and G is nontrivial. Hence the image of H is isomorphic to C_p via χ. If G were cyclic, classfuln […]
- ¶7: Proof of obstruction. A proper classful H in F has infinite free rank. Otherwise Marshall Hall's subgroup separability theorem gives a proper finite-index subgroup U of F containing H, but the finite transitive coset action on F/U has a derangement, contradicting classfulness. Fix an arbitrary finite S⊂H\{1}. Residual finiteness gives a finite-index normal subgroup K of F disjo […]
- ¶10: The paper *Almost cyclic groups* by Ikenaga ([arXiv:math/0511400](https://arxiv.org/abs/math/0511400)) attributes the finitely generated example to Guba. Minasyan, *Groups with finitely many conjugacy classes and their automorphisms*, Lemma 3.4 and Theorem 3.5, offers an independent published route via Osin's relative small cancellation ([arXiv:0704.0091](https://arxiv.org/abs/ […]

## 5. Independent route: compactness of finite cyclic characters and an explicit finite seed

[Comment 7211210006](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211210006) · 4193 UTF-16 code units · body checksum FNV-1a-32 `e8ec3d88` · direct curated source: no.

- ¶2: Let F=F(a,b), H a proper classful subgroup, and c∈H conjugate in F to [a,b]. Fix a prime p. Choose an exhaustion H_n of H by finitely generated free factors containing c (use a free basis of H). The following criterion requires no graded diagrams.
- ¶3: **Finite-character criterion.** Suppose for every n some character χ_n:H_n→F_p satisfies χ_n(c)=1 and c∉<<ker χ_n>>_F. Then 8.8(a) holds. The good characters on each H_n form a finite set, and restrictions of good characters are good. By König's lemma there is a compatible branch, giving χ:H→F_p. Put N=<<ker χ>>_F. If c∈N, a finite normal-closure expression uses only finitely m […]
- ¶4: **Finite presentations.** For a basis h_1,...,h_m of H_n and k_j=χ_n(h_j), the quotient is Q_n(k)=<a,b | c^p=1, h_j=c^{k_j} (1≤j≤m)>. Indeed these relators normally generate ker χ_n inside H_n: the presented quotient of H_n is generated by c of order dividing p, and χ_n ensures its order is p. Goodness is exactly c≠1 in Q_n(k). Thus each level is a finite list of finite present […]
- ¶5: **Perfectness obstruction.** Once H_n contains representatives h_a,h_b conjugate in F to a,b, respectively, the abelianization of Q_n(k) is generated by the image of c, which is trivial there since c is conjugate to [a,b]. Hence Q_n(k) is perfect. Moreover, any nontrivial quotient preserves c because killing c kills h_a,h_b and therefore a,b. Any nontrivial finite witness can c […]
- ¶7: **Remaining gap.** Find one fixed classful H and prime p for which the finite-character criterion holds at all levels, allowing arbitrary nontrivial quotients rather than requiring finite ones. Neither compactness nor the finite seed proves the requisite finite satisfiability. Literature searches still lead to Guba/Ivanov and later relative/iterated small cancellation construct […]

## 6. Independent route: uniform finite obstruction to bounded-dimensional matrix witnesses

[Comment 7211264526](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211264526) · 4055 UTF-16 code units · body checksum FNV-1a-32 `820ef16b` · direct curated source: no.

- ¶2: The fixed-prime finite-character approach is stronger than the original question. The following obstruction explains why extending the previous PSL_2 seed by searching matrix groups of a fixed dimension cannot give a complete proof.
- ¶3: **Lemma (finite test for the exponent-p law).** Let A,B∈GL_d(K), over an arbitrary field K, and p≥2 an integer. Put L=d^{2p}. If w(A,B)^p=I for every word w of length at most L in A^{±1}, B^{±1}, then every element of <A,B> has order dividing p.
- ¶5: **Corollary.** If p is prime and the group generated by A,B is finite, it cannot simultaneously satisfy the following conditions: [A,B]≠1; every word of length at most d^{2p} is conjugate inside <A,B> to a power of a distinguished element c of order p; and c∈<A,B>. Indeed the lemma forces exponent p, so the group is a finite p-group. Its abelianization is generated by the image […]
- ¶6: **No fixed dimension even without an exponent bound, for fixed equations.** Fix words x_w and integers k_w in advance and impose x_w w x_w^{-1}=a^{k_w} on a finite marked generating tuple containing a. Suppose every finite subsystem has a realization in GL_d(K) for some field K (fields may vary), preserving a fixed nontrivial commutator. By first-order compactness, using the fi […]
- ¶7: **Literature audit.** The 1999 paper of A. Ivanov (DOI 10.4064/cm-82-1-1-12) is about a finite set of conjugacy classes meeting cyclic subgroups, not directly a covering by conjugates of one cyclic subgroup. Recent unreviewed ProofForum preprint PF:2026.000032 (2026-11-06) builds countable periodic Frobenius groups via Coulon; its theorem does not give finite generation or clas […]
- ¶8: **Conclusion:** these are exclusion results, not a new solution. The finite-character method has not been shown to work at arbitrary levels. Fixed-dimensional matrix searches should not be continued as a strategy for a full proof. Unbounded-dimensional witnesses and nonlinear constructions remain unexcluded. No novelty or Lean-verification claim.

## 7. Fix one witness rather than prove an unnecessary family theorem

[Comment 7211285407](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211285407) · 2589 UTF-16 code units · body checksum FNV-1a-32 `c0d9fe3a` · direct curated source: no.

- ¶2: Guba's Theorem 2 already gives a single concrete recursively specified presentation, using no rank-one relators (English translation, §1, pp. 238–239; §7, pp. 276–277, [source](https://www.mathnet.ru/links/fd15d6000cba27975895871125caa91e/im1540_eng.pdf)). Fix the paper's parameters, one admissible weighted-length-first order, one allowed cube-free infinite word, and use the un […]
- ¶3: Finite generation is immediate. For each fixed word only finitely many words precede it (weighted length has strictly positive minimum letter weight); goodness survives quotients and each step removes its least exception. Thus all elements in the limit are conjugate to powers of a. If [a,b]=1 in G then this already holds at a finite rank. Lemma 23 implies a minimal diagram with […]
- ¶4: This is a complete short deduction using published Guba estimates for this fixed presentation, NOT a self-contained replacement for the estimates. Guba's original construction already specializes to a single example, and its parameters are fixed numbers; no general existence/classification/family result is needed beyond the diagrammatic justification of this one example. A fini […]

## 8. Verification of the fixed Guba witness against the exact statement (2026-11-27)

[Comment 7211302591](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211302591) · 3112 UTF-16 code units · body checksum FNV-1a-32 `970239f4` · direct curated source: yes.

- ¶2: **Verdict: valid complete mathematical solution to 8.8(a), using the published diagram lemma.** This is not a new proof of that lemma or a Lean verification.
- ¶3: Sources: the [18th Kourovka Notebook, archive of solved problems, entry 8.8(a)](https://eprints.maths.manchester.ac.uk/2087/1/18tkt.pdf); [Guba, A finitely generated complete group](https://www.mathnet.ru/links/fd15d6000cba27975895871125caa91e/im1540_eng.pdf), Theorem 2 (p. 233), construction (pp. 238–239), Lemma 23 (pp. 258–259), specialization (p. 276). Theorem 2 explicitly a […]
- ¶4: Let F=F(a,b), N_1=1, N_i=<<N_{i-1}, X_i C_i X_i^{-1} a^{-1}>>_F for i≥2, with C_i chosen exactly as in the specialized construction (least word not conjugate to any integral power of a at rank i−1, including a^0=1). The all-height relators used in Guba's proof have exactly the same normal closure as the single height-one relation: conjugation preserves all integral powers. This […]
- ¶5: 1. N is normal because the chain is ascending. G is generated by the images of a,b. 2. In the prescribed weighted-length-first order every word has finitely many predecessors (letter weights are positive). Goodness, meaning conjugacy to a power of a, is preserved by quotient maps; each step removes the least remaining bad word. Thus every fixed word becomes good after finitely  […]
- ¶6: All three original requirements are met. No finite truncation, arbitrary choice of conjugating words, proof of stronger properties, or separate proof of infinitude is needed. Remaining task: if a self-contained shorter proof is desired, replace or formalize the necessary graded-diagram survival estimate; the above verification invokes it as a published theorem, and is not an in […]

## 9. Noncyclicity: elementary rank-two certificate and perfect prefix (2026-11-27)

[Comment 7211352853](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211352853) · 3502 UTF-16 code units · body checksum FNV-1a-32 `2fdc4063` · direct curated source: no.

- ¶3: Rank 2 has the single algebraic relator X b X^{-1}=a, where X=X_2 is a positive word beginning in b and ending in a; see [Guba, §1, formula (4), properties 1.9–1.14, and §7](https://www.mathnet.ru/links/fd15d6000cba27975895871125caa91e/im1540_eng.pdf). Its abelianization is infinite cyclic, with a,b both mapping to 1.
- ¶4: **Elementary certificate that ab^{-1} survives rank 2.** Write X=x_0...x_{L-1} with ordinary (not weighted) length L. Put S(t)=sum_{x_j=b} t^j in F_2[t] and P(t)=(1-t)S(t)+t^L. Because X begins with b and ends with a, P has constant term 1 and degree L>0, hence is not a unit in F_2[t,t^{-1}]. Let M=F_2[t,t^{-1}]/(P), a nonzero ring with t invertible. In the semidirect product ( […]
- ¶6: **Alternative sufficient criterion: nontermination.** Independently of this tie order, every added rank is a proper quotient, since its chosen period was bad in the preceding group. If the limit were cyclic, the almost-cyclic property would imply G=<a>, so b=a^m in the limit for some integer m. This equation would hold at a finite rank. That rank would already be generated by a […]
- ¶7: **Next target.** For the fixed perfect-prefix variant, prove only a≠1 in the limit, or prove nontermination by a separate elementary argument. The published rank-one smoothness argument (Lemma 24(b)) also certifies survival of a but has indirect dependencies on the rank induction, so the main complexity is not yet eliminated. The Laurent polynomial calculation is a complete ele […]

## 10. Survival audit: a short-conjugator failure and a relation-module alternative

[Comment 7211409016](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211409016) · 3795 UTF-16 code units · body checksum FNV-1a-32 `1ac302ed` · direct curated source: no.

Sections: 1. Explicit failure of an arbitrary short replacement of the first two conjugators · 2. An algebraic sufficient condition instead of a perimeter bound · 3. Source audit and status

- ¶4: The first relation UbU^{-1}=a is equivalent to aba=bab, giving the braid group B_3. Put z=(ab)^3=(aba)^2, which is central. The second relation V(ab^{-1})V^{-1}=a is equivalent, using U^{-1}aU=b, to a³=ba²b. In B_3, ba²ba²=ba(aba)a=ba(bab)a=(ba)^3=z. Thus the second relation is precisely a^5=z. The resulting group P=<a,b | aba=bab, a^5=(ab)^3> is perfect: the first relation giv […]
- ¶5: Modulo <z>, use generators s=aba,t=ab; then s²=t³=1 and a=t^{-1}s. The quotient is the spherical triangle group (2,3,5), hence A_5 (the transformations are reversible). Thus P is nontrivial, and its center has finite index. Schur's theorem implies P' is finite; P=P', so P is finite. Every almost cyclic quotient of P is both finite cyclic and perfect, hence trivial. Consequently […]
- ¶7: Let F=F(a,b), N_i the normal closure of the single height-one relators R_2,...,R_i in the chosen original construction, and M_i=N_i/[F,N_i], an abelian group generated by their images. For the perfect-prefix variant, the inclusion induces an epimorphism M_i→F_ab=Z² with kernel (N_i∩[F,F])/[F,N_i] (Hopf formula for H_2(G_i,Z)). If rank_Q M_i≥3 for every i≥4, then N_i≠F because N […]
- ¶8: A weaker sufficient certificate is one nonzero class in the kernel for each i≥4. With R_2=X_2 b X_2^{-1}a^{-1}, R_3=X_3(ab^{-1})X_3^{-1}a^{-1}, their exponent vectors are (-1,1),(0,-1). Write (u,v) for the exponent vector of R_4. The class of R_4 R_2^u R_3^{u+v} lies in that kernel in every rank i≥4. Proving this *one fixed class* survives in M_i (even modulo a fixed prime) wou […]
- ¶10: Guba's paper explicitly specializes rank-one relations and proves Theorem 2 by the perimeter estimate (English translation p. 276, [source](https://www.mathnet.ru/links/fd15d6000cba27975895871125caa91e/im1540_eng.pdf)). The text is accessible, page-image retrieval timed out. Generalized small cancellation conditions tau'-C'(1/2) in Blufstein–Minian–Sadofschi Costa ([arXiv:2006. […]

## 11. Cross-check against repository results: exact quandle presentation and limitations

[Comment 7211433735](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211433735) · 4527 UTF-16 code units · body checksum FNV-1a-32 `d55fc3a3` · direct curated source: no.

Sections: 1. A precise alternative certificate using the free quandle (compare #55 and #64) · 2. Why the operator stabilization theorem (#6, #13) alone cannot establish nontriviality · Next target

- ¶2: Reviewed the issue inventory (#1–#70) and the relevant records #6, #13, #14, #19, #34, #55, #64, #67, #68. No previously established theorem directly proves survival of a or [a,b] in Guba's construction.
- ¶4: Use left translations L_x(y)=x▷y and ordinary function composition. Let G_i=<a,b | R_2,...,R_i> be any prefix of the chosen Guba presentation with R_2=X_2 b X_2^{-1}a^{-1}, and i≥2. Let Q_i be the quotient of the free quandle on x,y by the equations - R_j(L_x,L_y)(x)=x and R_j(L_x,L_y)(y)=y for every 2≤j≤i; - y=X_2(L_x,L_y)^{-1}(x). Words here act by translations and their inve […]
- ¶5: Claim: Q_i is isomorphic to the homogeneous quandle on G_i/H_i, H_i=<a>, with operation (gH_i)▷(hH_i)=gag^{-1}hH_i, where x=H_i and y=X_2^{-1}H_i.
- ¶8: This uses the free-object approach of #55/#64 but is a new reformulation, not a construction of the required model. The free permutation-table completion in #64 does not automatically respect arbitrary relator equations; it cannot be used as a black-box extension lemma here. A full finite connected nontrivial model is impossible: its inner group is a finite quotient of an almos […]
- ¶10: Whenever G is normally generated by a, the subgroup generated by all x a x^{-1} a^{-1} is normal, and the quotient by it is cyclic (a becomes central and normally generates the quotient). Therefore [G,conj_a]=G' as generated subgroups. In the perfect-prefix variant this is G, and the repeated operator series is stationary from rank 0. This statement is true even if G=1. Thus th […]

## 12. Quandle route: local product criterion and a concrete rank-two model

[Comment 7211467276](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211467276) · 4428 UTF-16 code units · body checksum FNV-1a-32 `6df65948` · direct curated source: no.

- ¶2: Use left quandle translations L_x(y)=x▷y. This entry narrows the exact target rather than imposing a prescribed exponent, simplicity or torsion-freeness.
- ¶3: **Exact local criterion.** Let Q be a connected non-singleton quandle generated by a finite set S containing o. Put K=Inn(Q) and T={L_x^m:x∈Q,m∈Z}. Then K=T iff for every x∈Q and m∈Z there are y∈Q, k∈Z such that L_x^m L_o and L_y^k agree on S. Equality on S implies equality on Q since both maps are automorphisms. T is invariant under conjugation in K and inverses. Connectedness […]
- ¶4: **Fixed-point version.** If additionally Stab_K(o)=<L_o>, then the local criterion is equivalent to requiring only that L_x^m L_o has a fixed point for every x,m. All point stabilizers are conjugate to <L_o>, so any permutation fixing a point lies in T. This is a one-variable, one-translation product test, not yet a construction. No stabilizer hypothesis is needed for the equal […]
- ¶5: **Converse/exactness.** For any witness G,a to 8.8(a), take H=<a>, Q=G/H with operation (gH)▷(hH)=gag^{-1}hH. Its inner group is the image of G acting on G/H because G is normally generated by a. Q is connected and non-singleton; the stabilizer of H is the image of H=<a>. Since G is finitely generated, K is generated by finitely many translations (expand a finite generating set […]
- ¶6: **Obstructions.** Any Q satisfying K=T has no nontrivial finite quandle quotient: the quotient is connected, its inner group is a finite quotient of K and hence cyclic, forcing a singleton. Also for every x,y∈Q and m,n∈Z there exists t with L_x^m(t)=L_y^n(t), because L_y^{-n}L_x^m is in T and fixes its translation label. In particular any two rows of the translation table coinc […]
- ¶8: **Next step:** seek a connected non-Latin infinite quandle using the equality-on-generators criterion, or a nontrivial model of each finite prefix of the Guba quandle presentation. Do not confuse a local rank-two certificate with an induction. No arbitrary permutation-table extension lemma from #64 is available for these identities. No new complete solution, novelty or Lean ver […]

## 13. Quandle forcing: exact collapse criterion and an obstruction to embedding-only completion

[Comment 7211523690](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211523690) · 6350 UTF-16 code units · body checksum FNV-1a-32 `a843356a` · direct curated source: no.

Sections: 1. Universal orbit quotient imposing translation relations · 2. Stronger obstruction to extracting a finite-generated witness from an embedding-only construction · 3. Consequence for the project

- ¶4: To impose a family of marked translation identities U_j=V_j (words in translations and their inverses), let N be the normal closure in G of the permutations U_j V_j^{-1}. The N-orbit equivalence is a quandle congruence: if u'=n u, then L_{u'}=n L_u n^{-1}; normality also gives compatibility with changing the second input and with inverse translations. In Q/N every imposed ident […]
- ¶5: Exact criterion: Q/N is non-singleton iff D is not contained in N, equivalently G/N is nonabelian. Indeed if N contains D it is transitive; if N is transitive, every pair of translations is conjugate via N, giving all differences in N. For a connected two-generated Q with distinct generators o,s, D is the normal closure of L_s L_o^{-1} in G: quotienting by this element identifi […]
- ¶9: Start with F(a,b) and form a countable increasing tower of torsion-free cyclic HNN extensions adjoining a stable letter to conjugate each nonidentity word eventually to a. The embedding and torsion theorems for HNN extensions give a countable nonabelian group K with exactly two conjugacy classes; its conjugation quandle Q=K\\{1} is connected and its inner group is K (center tri […]
- ¶11: Now let R be a finitely generated subquandle of Q, with finite generating set S, and H=<S>≤K. Every element of R is an H-conjugate of some element of S; Inn(R)=H/Z(H) since a conjugation acting trivially on S is precisely central in H. If R were connected, non-singleton and satisfied the local criterion, A=H/Z(H) would be a finitely generated noncyclic almost cyclic group. By f […]
- ¶12: If all central elements are elliptic and H has no global fixed vertex, Serre's lemma gives a hyperbolic element of H. Each central element commutes with every hyperbolic element and fixes its axis pointwise. Thus Z(H) fixes the convex hull of these axes pointwise, and the action on this nonempty H-invariant subtree descends to A. Property FA gives a fixed vertex, a contradictio […]
- ¶13: Standard references for the HNN and tree facts: [Encyclopedia of Mathematics, HNN-extension](https://encyclopediaofmath.org/wiki/HNN-extension); Serre, *Trees*, I.6 (elliptic action lemma). The application to finitely generated subquandles is an elementary deduction here, not a priority claim.
- ¶15: The countable extension construction gives the local translation-product property but cannot be compressed by merely selecting a finite-generated subquandle. The correct target remains a controlled sequence of quotient maps of a fixed finite-generated connected quandle, not a chain of embeddings. The exact obstruction at each step is whether the imposed discrepancy normally gen […]

## 14. Quandle homology: a fixed explicit cycle and a linear certificate for survival

[Comment 7211579228](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211579228) · 5967 UTF-16 code units · body checksum FNV-1a-32 `6cf07631` · direct curated source: no.

Sections: 1. Compute the adjoint group exactly · 2. A fixed explicit homology class · 3. A concrete linear-algebra research target

- ¶4: Write r=R_2=X_2 b X_2^{-1}a^{-1}. Then Adj(Q) ≅ E=F/([F,N] <<r>>_F). Use adjoint generators e_q with e_(u▷v)=e_u e_v e_u^{-1}. The marked generators o=H,s=X_2^{-1}H generate Q and hence their symbols generate Adj(Q). The relation r vanishes because s=X_2^{-1}·o. Each n∈N acts trivially on Q, so its image in Adj(Q) centralizes every e_q by equivariance. This gives E→Adj(Q). Conv […]
- ¶5: In F/[F,N], the image of r is central and has exponent vector (-1,1). Its cyclic subgroup therefore intersects F'/[F,N] trivially. Hence E'=F'/[F,N]. For perfect G the natural map π:E'→G is the universal central extension, with kernel H_2(G,Z) by Hopf's formula. See [Weibel, Introduction to Homological Algebra, Thm 6.8.8 and §6.9](https://djvu.online/file/WrPctxOTQCdBj), or [Co […]
- ¶6: By Eisermann, [Quandle coverings and their Galois correspondence, Thm 9.9](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/225/0/88456/quandle-coverings-and-their-galois-correspondence), H_2^Q(Q,Z) is the abelianization of the stabilizer of o in Adj(Q)'. Here that stabilizer is π^{-1}(H); it is abelian since its central kernel has cyclic […]
- ¶9: There is also a direct cycle description avoiding the universal central extension in the sufficient direction. For the right-operation convention u*v=L_v(u), start at o and traverse the letters of w from right to left. For a positive letter corresponding to L_v, append (u,v), and for a negative letter append -(L_v^{-1}u,v), where u is the current point. The boundary is current  […]
- ¶10: For any abelian coefficient group A, a normalized 2-cocycle f satisfies f(u,u)=0, f(u,v)+f(L_v u,t)=f(u,t)+f(L_t u,L_t v). If f(z_w)≠0 then Q is non-singleton and G is nontrivial. This sufficient implication uses only the cocycle equations (indeed on a singleton every normalized value vanishes). To check that the cycle is well chosen, choose a section s:Q→G and let g_v=s(v)a s( […]
- ¶12: Work with pairs of formal quandle terms on o,s, allowing both translations and inverse translations, before deciding equality. For each pair introduce a variable f(u,v) over F_2. Impose normalization, the displayed linear cocycle identity, equality of variables whenever an argument is changed by a proved equation in the presented quandle, and the single equation f(z_w)=1 (signs […]
- ¶13: The actual open step is proving consistency of these explicit linear constraints (or constructing a compatible cocycle) independently of Guba's survival estimates. The homology calculation is exact but alone does not establish nontriviality. Novelty and Lean verification have not been established. Literature search also checked Ikenaga [Almost cyclic groups](https://arxiv.org/a […]

## 15. Finite-dimensional reduction of the cocycle search; a checked rank-three test model

[Comment 7211619494](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211619494) · 4510 UTF-16 code units · body checksum FNV-1a-32 `1bf1e3d8` · direct curated source: no.

- ¶3: Use the perfect-prefix variant: F=F(a,b), N_i=<<R_2,...,R_i>>, G_i=F/N_i, Q_i=G_i/<a>, exp(R_2)=(-1,1), exp(R_3)=(0,-1). Work for i≥3. Let E=F/[F,N_i] and K be the preimage of <a> in E. Since N_i has central image generated by the relators, K is abelian and generated by a,R_2,...,R_i. The exponent-sum map E→Z² restricts to a surjection on K, because the first two relator vector […]
- ¶4: **Exact finite-variable criterion.** For a prime p, a homomorphism H_2^Q(Q_i;Z)→F_p with z_0↦1 exists iff there are λ_4,...,λ_i∈F_p such that every identity in the free group a^m = ∏_h g_h R_{j_h}^{ε_h} g_h^{-1}, ε_h=±1, satisfies m = ∑_{j≥4} n_j λ_j (mod p), where n_j=∑_{h:j_h=j} ε_h.
- ¶5: **Explicit test of the method, for a modified short prefix only.** For X_2=aba and X_3=aba³ (NOT Guba's actual words), take over F_5 A=[[-1,-1],[0,-1]], B=[[-1,0],[1,-1]]. Direct matrix multiplication verifies R_2(A,B)=R_3(A,B)=I, A^5=−I, and [A,B]=[[1,1],[1,2]]≠I. These checks were also executed in Python. A has order 10. Thus any identity of the displayed kind at rank 3 has 1 […]
- ¶6: **Consequences and limitation.** A successful parity proof for the actual relators must control signed counts in all identities with pure-a boundary, not just the total exponents in a,b (those are already used to eliminate R_2,R_3). The reduction gives a finite number of variables for each rank and a fixed cycle for every rank. It is not a proof that any rank of the actual Guba […]

## 16. One-step survival via the new relation kernel; group-algebra criterion

[Comment 7211661741](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211661741) · 3913 UTF-16 code units · body checksum FNV-1a-32 `ef721009` · direct curated source: no.

Sections: Exact group-algebra versions · Literature and actual applicability

- ¶2: Continue the perfect-prefix variant (G_i perfect for i≥3), with r the image of the next relator in G=G_i, K=<<r>>_G and B=G/K=G_{i+1}. The five-term homology sequence for 1→K→G→B→1 gives H_2(G,Z)→H_2(B,Z)→K/[G,K]→0. Consequently K/[G,K]≠0 implies B≠1; the quotient K/[G,K] is cyclic, generated by the image of r. An even weaker sufficient test is K_ab≠0: if B=1 then K=G is perfec […]
- ¶4: Over any field k write R=k[G], I=ker(augmentation R→k), J=ker(R→k[B]). The ideal J is generated on both sides by r−1. There are natural vector-space isomorphisms J/IJ ≅ k⊗_Z K_ab, J/(IJ+JI) ≅ k⊗_Z (K/[G,K]).
- ¶6: Sun's Cohen–Lyndon theorem ([2018 preprint, published 2020](https://arxiv.org/abs/1809.08762)) describes sufficiently deep filling kernels as free products of conjugate filling subgroups. A free product of infinite cyclic filling subgroups has nonzero abelianization, so this property would prove the one-step criterion. The newer [Cohen–Lyndon property in non-metric small-cancel […]
- ¶7: There is also a concrete obstruction to importing ordinary C(6) for the unmodified height-one rank-two presentation. Assuming the previously recorded positive-word properties of X_2 (starts b, ends a), the cyclically reduced relator R_2=X_2 b X_2^{-1} a^{-1} is a product of four pieces. X_2 is a common prefix of two distinct cyclic conjugates of R_2 and R_2^{-1}, with following […]

## 17. Actual Guba-word certificate at rank 3, and a uniform obstruction at rank 4

[Comment 7211730223](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211730223) · 5044 UTF-16 code units · body checksum FNV-1a-32 `97bb68e2` · direct curated source: no.

Sections: Exact matrix computation · No projective 2-dimensional continuation at rank 4 · Remaining target

- ¶3: Source: [Guba, pp. 238, 276–277](https://www.mathnet.ru/links/743a95bf0d1bc754a6cdcbeee59ccc67/im1540_eng.pdf), §1 and final remark: X_i=∏_{j=1}^{h+ω_i} b³ Q_i^j, h=10^20, ω_i∈{0,1}, r=10^70, λ=10^-80. The final remark resolves the corrupted OCR of formula (4). Page screenshot still redirects to Math-Net homepage, so the check is from the extracted text. Use the allowed variant […]
- ¶4: Let t(k) be popcount(k) mod 2. Take T_1 to be the first odd-length prefix ending in a and containing both letters; enumerate subsequent eligible prefixes in order. For this even shift, a prefix of length 2k+1 ending in a has k b's and k+1 a's, and is eligible exactly when t(36+k)=0. Its index in the T list is Z(36+k+1)-Z(36)-1, where Z(n)=floor(n/2)+(n mod 2)[t(floor(n/2))=0] c […]
- ¶6: Over F_5 let A=[[0,1],[4,3]], B=[[0,4],[1,3]]. The following were computed using exact integer arithmetic mod 5 in Python: Q₂(A,B)=[[0,1],[4,1]], Q₃(A,B)=[[3,2],[2,0]], X₂(A,B)=[[3,4],[4,4]], X₃(A,B)=[[0,4],[1,1]]. Then X₂ B X₂^-1=A and X₃ (A B^-1) X₃^-1=A. Also A^5=-I, ord(A)=ord(B)=ord(AB^-1)=10, ord(AB)=6, [A,B]=[[4,1],[0,4]]≠I. Closure of {A,B} under multiplication has 120  […]
- ¶8: This verifies that ab^-1 is nontrivial at rank 2; the exponent map at that rank shows it cannot be conjugate to a nonzero power of a, so C₃=ab^-1 is justified by the tie order. The rank-3 model is nontrivial and perfectness of the prefix follows from its two exponent vectors. Since ord(AB)=6 does not divide ord(A)=10, ab is still bad at rank 3. Thus C₄=ab can be selected by the […]
- ¶10: In fact, over ANY field K, if a,b,ab^-1,ab are all conjugate in PGL₂(K), the subgroup generated by a,b is solvable. First the determinant square-class homomorphism shows a,b have square determinant class: the classes of a,b,ab must coincide, forcing that class to be trivial. Lift to A,B∈SL₂(K), adjusting signs to have tr A=tr B=t. The standard identity tr(AB)+tr(AB^-1)=tr(A)tr( […]
- ¶13: Seek a nonlinear or higher-dimensional certificate for the next actual relator, or a uniform algebraic survival argument. The fixed rank-3 model cannot itself extend; its success does not establish an induction. Source search again found the known proofs through graded/relative small cancellation, not a simpler full independent proof. No Lean verification or priority claim.

## 18. Finite quandle approximations: exact local-embedding criterion and the missing finite-model property

[Comment 7211771607](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211771607) · 6410 UTF-16 code units · body checksum FNV-1a-32 `93d210b4` · direct curated source: no.

Sections: 1. A local limit need not preserve connectedness · 2. Fixed-relator criterion for the perfect-prefix Guba variant · 3. Finite local embeddability of quandles and inner groups · 4. Status and literature

- ¶6: Let F=F(a,b), G_i=F/<<R_2,...,R_i>>, and G=F/<<all R_j>>, with the fixed relators from the earlier comments. Assume only that the first two exponent vectors form an integral basis (so every G_i for i≥3 is perfect), a normally generates G_2, and the full relation list makes G almost cyclic. No survival lemma is assumed.
- ¶7: The following conditions are equivalent: (A) Every finite prefix G_i (i≥3) admits a nontrivial finite quotient. (B) Every such prefix admits a nonabelian finite simple quotient. (C) G has a nontrivial LEF quotient (locally embeddable into finite groups).
- ¶8: (A)⇒(B): a nontrivial finite image is perfect; choose a maximal proper normal subgroup. (B)⇒(C): choose marked finite simple quotients S_i generated by A_i,B_i. By diagonal extraction over the countable words in F, pass to a subsequence on which each word's equality to 1 is eventually constant. Its eventual-identity kernel is normal, contains every R_j, and omits [a,b] since ev […]
- ¶11: Define a local embedding of a finite subset of a quandle into a finite quandle to be an injection respecting each operation (and inverse operation) whose arguments and result belong to the subset. For a finitely generated quandle Q, local embeddability of Q into finite quandles implies Inn(Q) is LEF. Indeed, for a finite list of words in the generating translations, equality of […]
- ¶14: No proof of (A) for the actual relator sequence is known from our investigation; only the earlier rank-three certificate is available. No new higher-rank computation, no claim of full proof or novelty. The finite approximation route is a precise alternative but may be substantially stronger than the original survival problem.

## 19. Infinite normal-form quotient at rank 2; actual rank-3 extension test; strictness of the quandle tower

[Comment 7211811497](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211811497) · 6363 UTF-16 code units · body checksum FNV-1a-32 `4484f9b7` · direct curated source: no.

Sections: 1. Explicit infinite connected factor of the free two-generated quandle · 2. Actual computation: can the rank-3 finite model be lifted to an infinite abelian-kernel extension? · 3. Strictness of the actual homogeneous-quandle tower · Status

- ¶5: In fact this is universal among affine targets of the rank-2 marked presentation: in an Alexander module N, translate the image of o to zero and write v for the image of s, T for its module automorphism. The point equation X(v)=0 gives P(T)v=0. Therefore the Laurent-module map from M sending 1 to v is defined, respects the quandle operation, and is the unique such marked quandl […]
- ¶8: Let S=SL₂(F₅) and K=ker(G₃→S). The 120-sheeted covering of the presentation complex has cellular chain groups k[S]^2→k[S]^2→k[S]. The first boundary has rank 119 over every field, by connectedness. For the second boundary use the two Fox-derivative rows of R₂,R₃ evaluated in k[S] and their 120 left translates; this is a 240×240 matrix. A group word was evaluated as a pair (g,D) […]
- ¶9: Actual Python output: - |S|=120; Q₂=(0,1,4,1), Q₃=(3,2,2,0), X₂=(3,4,4,4), X₃=(0,4,1,1), row-major matrices; both relators evaluate to I. - For p=2,3,5,7,11,101 independently, rank(d₂ mod p)=121, hence dim H₁(K;F_p)=0. - In particular rank(d₂ over Q)≥121 by the nonzero minor mod 101, and ≤121 because im d₂≤ker d₁. Thus H₁(K;Q)=0 rigorously; K_ab is finite (K finitely generated  […]
- ¶11: For any greedy step G_i→G_{i+1} imposing X C X^-1=a with C bad (not conjugate to any power of a), the induced map Q_i=G_i/<a>→Q_{i+1} is NOT injective. If it were, the kernel of G_i→G_{i+1} would act trivially on Q_i, hence be contained in the stabilizer <a> of the marked point. In particular X C X^-1 a^-1∈<a>, implying C is conjugate to a power of a, a contradiction. This argu […]
- ¶12: Consequently, conditional on the infinite sequence of greedy steps, the direct-limit quandle cannot have a finite quandle presentation: it is a quotient of FQ(o,s) by the union of strictly increasing presentation congruences. A finite presentation on these generators would make that congruence finitely generated and hence equal to one finite-stage congruence, contrary to strict […]

## 20. Effective normal forms without a rewriting system; simple faithful reduction

[Comment 7211860247](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211860247) · 5628 UTF-16 code units · body checksum FNV-1a-32 `d375b5e4` · direct curated source: no.

- ¶3: **Word problem lemma.** Every finitely generated almost cyclic group G with a recursively enumerable presentation has decidable word problem. Fix a conjugate generator a and its order d (write d=0 for infinite order). On input w, enumerate integers k, words u, and finite products of conjugates of enumerated relators, dovetailing until a certificate of u w u^-1=a^k is found. Alm […]
- ¶5: **Simple reduction (not an extra hypothesis on the original problem).** For any noncyclic finitely generated almost cyclic G, its abelianization is cyclic and finite: if infinite, the image of a has infinite order, and every element of G' is conjugate to a^0, contradiction. Thus H=G' has finite index and is finitely generated. H is almost cyclic with conjugate generator a^d, wh […]
- ¶6: **Canonical quandle normal forms.** For S as above and c its conjugate generator, take the conjugacy quandle Q=c^S rather than the homogeneous quandle S/<c>. This avoids any separate membership algorithm for the cyclic subgroup or assumptions on its centralizer. The group S acts faithfully by conjugation, since the conjugates of c generate S and S is centerless. Choose finitely […]
- ¶7: For recursive S, order words in its fixed finite alphabet by shortlex. Represent a quandle element by a conjugator w, meaning w c w^-1. Define nf(w) to be the first word v in shortlex with v c v^-1=w c w^-1. This is an effective finite search, testing equality by the word-problem lemma, and stops no later than w. The set of normal forms is decidable. For normal forms u,v the le […]

## 21. Complete alternative existence proof via cyclic HNN extensions and residualizing epimorphisms (not self-contained)

[Comment 7211892647](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7211892647) · 6207 UTF-16 code units · body checksum FNV-1a-32 `2cd7e363` · direct curated source: no.

- ¶2: This closes the *existence* argument for a different sequence of two-generated quandle quotients, without invoking Guba's construction or Osin's two-conjugacy-class existence theorem. It imports two substantial published theorems of hyperbolic group theory; it is NOT an elementary independent proof of their content, nor a proof about our previously fixed Guba relators.
- ¶3: **Inputs, checked from text and page images.** Kharlampovich–Myasnikov, [Hyperbolic groups and free constructions](https://arxiv.org/abs/math/9605205), Corollary 1, printed p.572: separated cyclic HNN extensions of hyperbolic groups are hyperbolic. In particular identifying two nonconjugate maximal cyclic subgroups in a torsion-free hyperbolic group satisfies separation, since  […]
- ¶4: **One-step lemma.** Suppose G=<a,b> is non-elementary torsion-free hyperbolic, C_G(a)=<a>, and [a,b]≠1. Given g in G, there exists a quotient with the same three properties in which g is conjugate to a power of a. If already so, use the identity. Otherwise write g=c^m where c generates its maximal cyclic subgroup and m≠0. The maximal cyclic groups <c> and <a> cannot be conjugat […]
- ¶6: Apply the residualizing theorem to D=G≤H and M containing 1,a,[a,b] (and, optionally, any prescribed finite ball in G). Its quotient map phi:H→P restricts to an epimorphism G→P; the images of a,b generate P, the commutator survives, and C_P(phi(a))=<phi(a)>. The relation tct^-1=a yields phi(t)phi(g)phi(t)^-1=phi(a)^m. This proves the lemma, with the optional preservation of any […]
- ¶7: **Induction and quandle limit.** Start with F(a,b) and process b first, then enumerate every word in a,b and their inverses. Use the one-step lemma each time. The first step ensures b conjugate to a (choose c=b,m=1); all later steps preserve this equation. Let G∞ be the direct limit of the epimorphisms. It is generated by a,b, [a,b] remains nonidentity (an equality in a sequent […]

## 22. Lean formalization started (conditional algebraic layer)

[Comment 7213164989](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213164989) · 1758 UTF-16 code units · body checksum FNV-1a-32 `47a5add8` · direct curated source: no.

- ¶3: - [Issue070.lean](https://github.com/555tery/quandle-orbit-series/blob/lean/kourovka-8-8a/lean/QuandleResearch/Questions/Issue070.lean): exact universe-zero existential target, free group on Fin 2, Good predicate and quotient-conjugacy equivalence, directed supremum and normality, conditional answer_of_chain, normal-closure prefixes, greedy coverage and answer_of_greedy_relator […]
- ¶4: Latest commit: 1fd3d28c8a600896fec3d3e33345a4b38fbf397c. The available commit-status query returned no statuses and the PR-filtered workflow query returned no runs. No local Lean executable is available. Thus these are committed source drafts, not yet kernel-verified results. No `sorry` or extra axioms are declared in the source; the survival and choice conditions are explicit  […]

## 23. Lean progress: actual greedy recursion (not yet compiled)

[Comment 7213228919](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213228919) · 1770 UTF-16 code units · body checksum FNV-1a-32 `5e0ef857` · direct curated source: no.

- ¶2: Added [Greedy.lean](https://github.com/555tery/quandle-orbit-series/blob/lean/kourovka-8-8a/lean/QuandleResearch/Proofs/Kourovka88a/Greedy.lean) on the isolated branch. For arbitrary words : Nat → F and conjugators X : Nat → F, nextRelator uses classical Nat.find to select the least bad index, or returns 1 if none exists. greedyStages recursively takes the normal closure of the […]

## 24. Lean progress: weighted words and all-height relations; first compiler result

[Comment 7213293847](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213293847) · 2773 UTF-16 code units · body checksum FNV-1a-32 `61e3ba4e` · direct curated source: no.

- ¶2: CI run [45963577929](https://github.com/555tery/quandle-orbit-series/actions/runs/45963577929), job 140386842674, confirmed that Issue070.lean compiled (the exact statement and algebraic conditional reduction). The Greedy module failed at the obsolete/nonexistent name Subgroup.normalClosure_le. The log also reported legacy module imports, deprecated dif_pos/dif_neg, and stylist […]
- ¶3: New source modules: - [Words.lean](https://github.com/555tery/quandle-orbit-series/blob/lean/kourovka-8-8a/lean/QuandleResearch/Proofs/Kourovka88a/Words.lean): Mathlib FreeGroup.toWord, integer rescaling of weights 1 and 10^80, append and positivity lemmas, explicit finite list covering a weighted ball, proposed exact commutator weight 2+2*10^80 and its nonidentity, and conditi […]
- ¶4: Latest commit 9af3fff7aa4a49c300f740fdfda33311fe0bb9fc. The query for the new commit's PR workflow runs returned an empty list at the time of this update; the new code has not been verified. Mathlib API documentation confirms FreeGroup.toWord and mk_toWord. The original Guba PDF again timed out/redirected to Math-Net's homepage, so the precise long-word recipe was not independe […]

## 25. Lean progress: actual weight-minimal recursion and finite-ball descent

[Comment 7213412949](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213412949) · 2308 UTF-16 code units · body checksum FNV-1a-32 `a352bf83` · direct curated source: no.

- ¶2: The dedicated CI [run 45964030033](https://github.com/555tery/quandle-orbit-series/actions/runs/45964030033) compiled Issue070 again, but Greedy failed at line 75: `simpa only [h] using hr` did not identify subgroup membership with carrier-set membership after simplification. Replaced it by `subst w; exact hr` (commit 149b814b7360bd4a527e27cab9e994a97477ebd9); its dedicated run […]
- ¶3: New [WeightedGreedy.lean](https://github.com/555tery/quandle-orbit-series/blob/lean/kourovka-8-8a/lean/QuandleResearch/Proofs/Kourovka88a/WeightedGreedy.lean) implements MinBad, existence by Nat.find of the minimum integral weight, finite badBall using weightedBallCover, monotone inclusion and strict cardinality decrease when a bad word in the ball is repaired. The theorem weig […]
- ¶4: The precise tie precedence, actual cube-free positive prefix construction and graded diagram argument have not been implemented. Default arbitraryWeightedSelector is not claimed Guba-admissible. All new proofs are uncompiled source drafts. No sorry or new axiom declaration. The original problem remains unchanged. The audit and dedicated CI now include 42 theorem names, building […]

## 26. Lean progress: recursive stages versus all-rank, all-height presentations

[Comment 7213456343](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213456343) · 1747 UTF-16 code units · body checksum FNV-1a-32 `7948b1c4` · direct curated source: no.

- ¶3: In [WeightedGreedy.lean](https://github.com/555tery/quandle-orbit-series/blob/lean/kourovka-8-8a/lean/QuandleResearch/Proofs/Kourovka88a/WeightedGreedy.lean) drafted weightedRankRelator and weightedStages_eq_stage, identifying the recursive subgroup with the normal closure of preceding height-one relators. Defined weightedRankHeightRelator and weightedHeightStage (all integral  […]
- ¶4: Latest commit [98d4bdf](https://github.com/555tery/quandle-orbit-series/commit/98d4bdfaf3bf4f181047961b2d85f41523fc5e10); PR-filtered workflow query returned no runs yet. New lemmas and compiler fix remain unverified. No change to the original target; no claim that an admissible Guba tie order/long-word sequence or survival has been established. PR #71 remains draft, main and Q […]

## 27. Lean progress: positive-word weights and repair of rank-height bridge

[Comment 7213534452](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213534452) · 1483 UTF-16 code units · body checksum FNV-1a-32 `3bdab2aa` · direct curated source: no.

- ¶3: Extended Words.lean with 14 drafted theorems: rawWeight monotone under sublists, nonincrease under free reduction, weighted multiplication triangle inequality, reduction of positive words, their reduced-word and concatenation formulas, exact additive weights under positive multiplication, raw repeated-letter weight, exact integral weights of a^k and b^k, positive repeated-word  […]

## 28. Lean progress: explicit cube-free positive word

[Comment 7213595749](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213595749) · 1508 UTF-16 code units · body checksum FNV-1a-32 `7913a4d4` · direct curated source: no.

- ¶3: Added CubeAt s p d (pointwise equality of three consecutive length-d blocks), adjacent_eq_odd, no_odd_cube (adjacent equal pairs can only begin at odd positions, so an odd-period cube forces alternation over an odd period, a contradiction), cube_even_descend (subsample every second letter), and cubeFree_of_binary_rec (least positive cube period cannot exist). Defined thueMorse  […]

## 29. Lean progress: Guba's actual prefix selection and quadratic weight

[Comment 7213629747](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213629747) · 1751 UTF-16 code units · body checksum FNV-1a-32 `200960fe` · direct curated source: no.

- ¶2: Re-audited the extracted English text of Guba, pp. 234, 238, 240 and 277, at https://www.mathnet.ru/links/743a95bf0d1bc754a6cdcbeee59ccc67/im1540_eng.pdf . Page-image request for p.238 redirected to Math-Net homepage; formula (4) still has OCR errors, but the final remark explicitly confirms the b^3 Q_i ... b^3 Q_i^h formula. The text specifies successive odd-letter-length pref […]
- ¶3: Audit expanded to 89 theorem names. Latest commit b6b0e3298b2e1d88ed7e5b373c5dd500a7ae03aa. Previous dedicated CI 45966057513 was still on lake update when inspected and subsequently cancelled by pushes; new run initially not returned. No successful kernel verification of the newly drafted proofs yet. No sorry or new axioms, original target unchanged. PR #71 remains draft.

## 30. Lean progress: resolvent interval lemma (property 1.9)

[Comment 7213694076](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213694076) · 1499 UTF-16 code units · body checksum FNV-1a-32 `6d175e7e` · direct curated source: no.

- ¶2: Source checked: Guba, English translation pp. 234, 239–240, property 1.9 (Math-Net text; screenshot timed out). Constants h=10^20, epsilon=1/120, beta=10^-17. Added 12 drafted theorems in Words.lean: generic markerInterval_of_large with strictly positive prefix increments S(j+1)=S(j)+D+(j+1)L; positive-weight prefix comparability; conversion from nested weighted intervals to li […]

## 31. Lean progress: discharge the extra weight bound in property 1.9

[Comment 7213743288](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213743288) · 1651 UTF-16 code units · body checksum FNV-1a-32 `c77397dc` · direct curated source: no.

- ¶3: Added six drafted theorems, including mk_eq_a_zpow_of_light, eq_a_zpow_of_light, good_a_zpow, weight_ge_of_bad, chosenEvenPrefix_weight_ge and guba19_chosen_resolvent. Every raw word weighing less than 10^80 uses only signed a-letters and represents a power of a, so any bad C weighs at least 10^80. The prefix threshold |Q|>10^70|C| therefore implies |Q|≥6*10^80, with no further […]

## 32. Lean verification pass

[Comment 7213775518](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213775518) · 1010 UTF-16 code units · body checksum FNV-1a-32 `38adf5e8` · direct curated source: no.

- ¶2: The intermediate dedicated CI run 45967028020 (commit 44778e0) completed and exposed two additional diagnostics in the short-word layer beyond the interval errors already fixed by b8e8199: the singleton-list multiplication rewrite left a definitional equality goal in mk_eq_a_zpow_of_light, and good_a_zpow emitted the redundant simp warning. Replaced the former by the symmetric  […]

## 33. Dependency research — reusable geometry before new Lean proofs

[Comment 7213934853](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213934853) · 3957 UTF-16 code units · body checksum FNV-1a-32 `c017fb22` · direct curated source: no.

- ¶2: Inspected Small-Groups source at `4a302a9ce13b5aa39f1db413df511be39df4ef31` (https://github.com/32805433/Small-Groups/tree/4a302a9ce13b5aa39f1db413df511be39df4ef31/SmallPresentation). The direct `metric_factor_injective` theorem assumes relative syllable C′(1/6); it is not the graded survival theorem. The literal height-one Guba row X C X⁻¹ a⁻¹ and its inverse both contain X af […]
- ¶3: More useful: the low-level signed-word layer is independent of any explicit metric hypothesis in its checked interfaces. `SmallCancellationGeometryIdentityBoundary`: WordSection/chosenSection, block/boundary_evaluates, pairing/ribbon_noncrossing; `SmallCancellationGeometryIdentityDarts` and `IdentityBands`: retain occurrence indices and suppress corridors; `SmallCancellationGeo […]
- ¶4: Compared openai/math at `3344da59991ed94f9ba711217b29c1d760badfa6` (https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/GroupTheory/Hyperbolic). TriangleFilling.lean provides actual finite planar maps, boundary lists, folds, wedges, mirrors; Dipoles.lean provides Dipole.cancel and exists_noDipole; FullGluing has trace invariance. These are usef […]
- ¶5: Suggested integration order: pin Small-Groups source, port/test only the needed module closure against our Mathlib 4.36.0 (Small-Groups pins 4.35.0; openai/math 4.34.1), build and audit with same allowed axioms. Next test a concrete normalClosure membership → Peiffer identity with distinguished boundary word → finite labeled ribbon via existing constructors; preserve original r […]

## 34. Formalization resumed: rank-height identity → finite ribbon

[Comment 7213983335](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7213983335) · 2144 UTF-16 code units · body checksum FNV-1a-32 `85c427d5` · direct curated source: no.

- ¶3: Added `lean/Experiments/Kourovka88aGeometry.lean`: an actual proof draft using the pinned MIT Small-Groups implementation, not a fresh diagram definition. `exists_peiffer_expression` reuses normalEvaluation_surjective and Peiffer.evaluation_mk to express a normal-closure member; `markedRows`, `markOccurrence`, `boundaryIdentity` give a unique marked boundary occurrence with sig […]
- ¶4: Added separate workflow `.github/workflows/kourovka-geometry.yml`: fetches exact Small-Groups commit 4a302a9ce13b5aa39f1db413df511be39df4ef31, aligns only toolchain/dependency configuration on the disposable runner to Mathlib/Lean 4.36.0, builds the imported module closure plus local WeightedGreedy, and elaborates/audits nine bridge declarations with only propext, Classical.cho […]

## 35. Literal height words and spherical ribbon realization

[Comment 7214051772](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214051772) · 1728 UTF-16 code units · body checksum FNV-1a-32 `5bacb751` · direct curated source: no.

- ¶2: Focused CI 45968796058 for 3adf677 passed both compilation and the strict 107-theorem axiom/lint audit. Full unrelated library CI 45968796050 fails in pre-existing AbelianExtensions (removed LowDegree import), Groups (commutator/lower-central API), and Biquandle (reserved `over`); those modules were left untouched. Geometry integration 45968796084 was still preparing the pinned […]
- ¶3: Added rawNatPow/rawIntPow and literalHeightWord in Heights.lean, with four drafted proof declarations: rawNatPow_eval, rawIntPow_eval, literalHeightWord_eval, literalHeightWord_zero. Keep X.toWord, literal repeated C.toWord, inverse X, and inverse power of a as separate concatenated segments, zero height contributes []. Updated the experimental rankHeightRows to use the literal […]
- ¶4: Located and used upstream `SmallCancellationGeometryIdentityPlanarity.relatorRibbon_euler` at pinned commit 4a302a9. Added boundaryRibbon_euler and rankHeightRibbon_euler, directly asserting spherical Euler equality of the actual constructed ribbon (possibly multiple components). Extended independent geometry CI to build the planarity module and audit 11 declarations; baseline  […]

## 36. Same-rank height-merger algebra and CI repairs

[Comment 7214226709](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214226709) · 1525 UTF-16 code units · body checksum FNV-1a-32 `f6c54abd` · direct curated source: no.

- ¶2: Focused run 45969509523 failed only in literalHeightWord_eval at zero (simp had rewritten 1 to mk [] too early), plus deprecated if_neg; repaired using explicit change/← FreeGroup.one_eq_mk and ite_eq_right. Geometry run 45969509478 got past NormalGeneration after the Abelianization qualification, then failed in upstream RelationCoordinates.conjugation at the old positional Nor […]
- ¶3: Added five draft theorems in Heights.lean: heightRelator_zero, heightRelator_add, heightRelator_neg, heightRelator_merge, heightRelator_merge_cancel. For R(k)=X C^k X⁻¹ a⁻ᵏ, R(k+l)=R(k) a^k R(l) a⁻ᵏ; conjugated occurrences with bases u and u a^k combine to the conjugate of R(k+l); l=-k gives identity. Added weightedRankHeightRelator_add/zero to specialize this to the actual rec […]

## 37. Minimal-period proof layer

[Comment 7214285776](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214285776) · 1352 UTF-16 code units · body checksum FNV-1a-32 `31eda822` · direct curated source: no.

- ¶2: Added eight drafted results in WeightedGreedy.lean, using Mathlib v4.36.0 FreeGroup.CyclicallyReduced rather than a new cancellation algorithm: good_conjugate_iff, minBad_shorter_good, minBad_cyclicallyReduced, minBad_quotient_length, minBad_proper_factor_good, good_pow, rawWeight_rawNatPow, minBad_not_literal_power. The cyclic reduction decomposition c.toWord = u ++ v ++ invRe […]

## 38. Periodic factor bounds via Mathlib Fine–Wilf

[Comment 7214454147](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214454147) · 1504 UTF-16 code units · body checksum FNV-1a-32 `c433c604` · direct curated source: no.

- ¶3: Added thueFactor_period_bound: for thuePrefix n = p ++ v ++ r, positive d and List.HasPeriod v d imply v.length < 3*d by the already proved cube-free property. Added thueFactor_twoPeriods_bound using Mathlib List.HasPeriod.gcd under the exact Fine–Wilf threshold; gubaEvenPrefix_period_bound specializes the result to selected prefix words. These bounds concern ordinary letter co […]

## 39. Exact literal separator positions

[Comment 7214520803](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214520803) · 1409 UTF-16 code units · body checksum FNV-1a-32 `eef46750` · direct curated source: no.

- ¶2: Focused run 45972090060 failed in the new periodic-factor proof because `getElem?_pos` is a root-namespace core theorem, not `List.getElem?_pos`. Verified the declaration in Lean 4.36 Init/GetElem.lean and corrected all occurrences in d24cd138. Geometry run 45972090073 was still preparing dependencies when last inspected. Last fully successful focused audit remains 118 declarat […]
- ¶3: Added 19 drafted marker lemmas in Words.lean: `TripleBAt w i` is the exact three b letters at positions i,i+1,i+2. The guarded seam theorem `tripleBAt_guarded_append` excludes all crossings when either the last left letter or the first right letter is a. The cube-free Thue–Morse theorem excludes bbb within Q; the chosen prefixes have first/last a, so all repetitions of Q remain […]

## 40. Complete resolvent positions

[Comment 7214555065](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214555065) · 1466 UTF-16 code units · body checksum FNV-1a-32 `0a180f88` · direct curated source: no.

- ¶3: Added eight draft results in Words.lean: repeated_length, longBlock_length, longRaw_length_step, longRaw_length_strictMono, tripleBAt_factor_iff, resolvent_tripleB_iff, resolvent_occurrence_gap, samePrefix_resolvent_position. A complete resolvent has exactly two bbb markers; any literal occurrence in another long word matches consecutive block starts (otherwise an interior mark […]

## 41. Recovering the selected prefix from a complete resolvent

[Comment 7214608927](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214608927) · 1756 UTF-16 code units · body checksum FNV-1a-32 `c54075a6` · direct curated source: no.

- ¶2: Focused run 45972571063 and geometry run 45972571250 failed on explicit arguments of core getElem?_pos (the exact signature takes container, index, proof) and decidability of TripleBAt at the concrete separator. Repaired the calls and unfolded TripleBAt before decide. Upstream geometry remains compiled, local bridge not yet audited.
- ¶3: Added nine draft theorems: gubaEvenPrefix_odd_length, gubaEvenPrefix_dividing_period, repeat_take_base, repeat_hasPeriod, repeat_base_infix, commonPower_fineWilf_threshold, gubaEvenPrefix_commonPower, gubaEvenPrefix_resolvent_eq, gubaEvenPrefix_resolvent_occurrence. An odd-length cube-free prefix has no proper positive period dividing its length: length < 3d and divisibility le […]

## 42. Weighted overlap of positive conjugating words

[Comment 7214645365](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214645365) · 1679 UTF-16 code units · body checksum FNV-1a-32 `3dd6bfcd` · direct curated source: no.

- ¶2: Geometry CI 45972806115 failed only in local Words.lean; the previously reported getElem?_pos/TripleBAt errors were already addressed in 9c248bf. The additional failures were a simplification of longBlock_length (wrong normal form of natural addition) and omega not identifying beta-equivalent expressions from strict monotonicity in resolvent_occurrence_gap. Fixed the exact leng […]
- ¶3: Added guba_long_overlap_alignment, guba_long_overlap_bound, guba_chosen_overlap_bound in Words.lean. If the positive literal common factor z has weight exceeding |X(Q)|/(240*10^17), property 1.9 places a complete resolvent inside z. The cross-prefix occurrence theorem forces Q=V and identifies the absolute position of that resolvent in both words; subtracting the shared interna […]

## 43. Coupled quotient/prefix recursion and repair of the overlap layer

[Comment 7214711049](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214711049) · 1556 UTF-16 code units · body checksum FNV-1a-32 `15e9e37f` · direct curated source: no.

- ¶3: Added gubaState pick : Nat → Subgroup F × Nat, which couples the greedy subgroup recursion with the previous chosen prefix weight, choosing the next Q by the existing least-index condition. gubaConjugatorChoice reads the stored previous weight. Drafted gubaState_stage (equality with the earlier weightedStages construction), gubaState_weight_mono, gubaState_active_weight_lt, gub […]

## 44. Two-sided overlap estimate for actual active ranks

[Comment 7214738049](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214738049) · 1270 UTF-16 code units · body checksum FNV-1a-32 `20ce98c5` · direct curated source: no.

- ¶2: Added activePrefix and activeLongWord in WeightedGreedy.lean, with activePrefix_weight, activePrefix_weight_ge, activePrefix_ne, activeLongWord_eval, activeLongWord_overlap_bound and activeLongWord_overlap_bound_both. The prefix-weight theorem ties the literal prefix to the stored recursive state; distinct active ranks have unequal prefix weights, hence distinct prefixes. The e […]

## 45. Signed height-row boundary weights and CI repair

[Comment 7214784068](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214784068) · 1455 UTF-16 code units · body checksum FNV-1a-32 `b4ed62f2` · direct curated source: no.

- ¶3: Added five drafted lemmas in Heights.lean: rawWeight_invRev, literalHeightWord_positive_sides, literalHeightWord_weight, positiveWeight_eq_rawWeight_map, positive_side_inverse_weight. These retain both signed conjugating sides of the height row (positive reading and inverse reversed reading) and establish the exact raw perimeter weight 2|X|+rawWeight(C^k)+rawWeight(a^k). This i […]

## 46. Strict verification of accumulated apparatus (no new mathematical results)

[Comment 7214864499](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214864499) · 1601 UTF-16 code units · body checksum FNV-1a-32 `fb314e58` · direct curated source: no.

- ¶2: Static coverage audit on bd07ce5: all 244 named declarations in Issue070/Greedy/Words/Heights/WeightedGreedy and all 26 named declarations in Kourovka88aGeometry are now listed in both #print axioms and the respective CI allowlist verification, with no missing/extra/duplicate names. Previously only 184+18 were individually listed. No sorry/admit/axiom/unsafe/native_decide/imple […]

## 47. First complete local strict audit; geometry import repair

[Comment 7214959531](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7214959531) · 925 UTF-16 code units · body checksum FNV-1a-32 `c76b8738` · direct curated source: no.

No explicit claim signal selected; inspect source before ruling out results.

## 48. Geometry run 45975624061 successfully compiled dependencies and elaborated the entire bridge except exists_peiffer_expression at line 34: missing DecidableEq (F × I). Of the 26 axiom reports, 22 contained only permitted axioms and

[Comment 7215054718](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215054718) · 532 UTF-16 code units · body checksum FNV-1a-32 `336d0a76` · direct curated source: no.

No explicit claim signal selected; inspect source before ruling out results.

## 49. Exact active-rank row readings after green baseline

[Comment 7215464237](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215464237) · 1029 UTF-16 code units · body checksum FNV-1a-32 `781a59bc` · direct curated source: no.

- ¶2: Both specialized strict audits on ce5a98e passed (244 local, 26 geometry). Added five draft geometric lemmas without modifying the verified local core: guba_rankHeightRows_active (actual active rank row equals the four displayed blocks using activeLongWord), guba_rankHeightRows_nonempty (nonempty rows must have active ranks and nonzero height), boundaryRibbon_interior_read (exa […]

## 50. Direct paired-side overlap

[Comment 7215529081](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215529081) · 1054 UTF-16 code units · body checksum FNV-1a-32 `a5957830` · direct curated source: no.

- ¶2: Added four draft lemmas: read_factor_lift (using List.map_eq_append_iff), boundaryRibbon_interior_factor (literal word factor lifts to consecutive darts of the actual based boundary), boundaryRibbon_paired_positive_eq (positive factors agree when their signed readings are inverses and the darts are paired in reverse order), boundaryRibbon_direct_long_overlap (quantitative bound […]

## 51. Lower-rank path replacement at a minimal period

[Comment 7215586103](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215586103) · 1297 UTF-16 code units · body checksum FNV-1a-32 `5a3db279` · direct curated source: no.

- ¶2: Added four draft local lemmas (ff815e7): quotient_paths_eq, minBad_factor_weight_min, minBad_factor_boundary_weight, activePeriod_factor_boundary_weight. If c is MinBad N, c.toWord=p++v++r, and mk(v++invRev u)∈N, then rawWeight v≤rawWeight u: substitute u in c, obtain the same quotient element, apply minBad_quotient_length and the raw-word upper bound, cancel the unchanged pref […]

## 52. Green direct-overlap baseline; lower-rank connectors and cyclic rotations

[Comment 7215625380](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215625380) · 1189 UTF-16 code units · body checksum FNV-1a-32 `6ade85e2` · direct curated source: no.

- ¶2: Both specialized strict runs on 09b7c96 succeeded: reduction 45979602696 verified 244 local named declarations, geometry 45979602642 verified 35 bridge declarations, total 279. The direct paired-side overlap bound is now kernel-checked with only permitted axioms.
- ¶3: New draft lemmas in 11aaed8: quotient_quadrilateral_eq, minBad_factor_quadrilateral_weight, minBad_rotation. From mk((v++t)++invRev(s++u))∈N infer quotient equality v=s*u*t^{-1}; for a factor v of a minimal bad period this yields rawWeight v≤rawWeight u+rawWeight s+rawWeight t, charging both connector paths explicitly. Also a cyclic rotation of a minimal bad word remains minima […]

## 53. Exact cyclic cuts and integer powers of minimal periods

[Comment 7215660987](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215660987) · 1211 UTF-16 code units · body checksum FNV-1a-32 `d3d41d1a` · direct curated source: no.

- ¶2: Added seven draft lemmas in ea9bbc3, without changing any hypotheses or using new libraries: rawWord_eq_of_sublist_weight (strictly positive letter weights imply equal-weight sublists are equal); minBad_rotation_toWord (rotated minimal period retains the literal spelling); minBad_cyclicFactor_quadrilateral_weight (connector estimate for a factor of one cyclic rotation, includin […]

## 54. Perimeter threshold and exact final target

[Comment 7215726551](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215726551) · 1403 UTF-16 code units · body checksum FNV-1a-32 `20a72682` · direct curated source: no.

- ¶3: Added three draft geometry lemmas in 435f585: guba_rankHeightRows_weight (exact literal perimeter 2|X_i|+|k||C_i|+|k|); guba_rankHeightRows_large (for any nonempty row R, 5|[a,b]|<4|R| by the existing exact long-word weight formula); answer_of_guba_large_cell (if every nontrivial element of the actual finite-stage normal closure has a nonempty row R with 4|R|<5|w|, then the exa […]

## 55. Minimal signed expressions and same-rank algebraic mergers

[Comment 7215785026](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215785026) · 1445 UTF-16 code units · body checksum FNV-1a-32 `63086896` · direct curated source: no.

- ¶2: Added MinimalExpression, exists_minimalExpression, peiffer_evaluation_append, minimalExpression_block_length, minimalExpression_no_cancel_pair, minimalExpression_no_trivial_term, exists_minimal_rankHeight_expression, minimal_rankHeight_no_merge_pair (5ac507b). Minimization over actual Peiffer expressions uses Nat.find on occurrence count. Any consecutive block admitting a repla […]

## 56. Normalize signed orientations into heights

[Comment 7215885077](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7215885077) · 1392 UTF-16 code units · body checksum FNV-1a-32 `6f0a13fd` · direct curated source: no.

- ¶3: Added eight draft declarations in 12aa759: rankHeightRel_neg, positiveHeightOccurrence, positiveHeightOccurrence_term/sign/rank/evaluation, exists_positive_minimal_rankHeight_expression, minimal_rankHeight_nonzero_height. A negative occurrence of R_(j,k) based at u is replaced by a positive occurrence of R_(j,-k) based at u*a^k, using R_(j,-k)=a^(-k)R_(j,k)^(-1)a^k. The map pre […]

## 57. Mandatory paranoid replay in both CI jobs

[Comment 7216011695](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216011695) · 1530 UTF-16 code units · body checksum FNV-1a-32 `b7968fba` · direct curated source: no.

- ¶2: Added `lake comparator --config ... --paranoid` to the local and geometry workflows, with bubblewrap enabled (Ubuntu 22.04, same sandbox setup as Q525), executable presence checks for all six kernels, exact success markers required for each kernel and archived logs/config. The strict existing #print axioms whitelist and warning checks remain unchanged. The generator lean/script […]

## 58. Separated-pair normalization by a block Peiffer exchange

[Comment 7216072112](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216072112) · 1061 UTF-16 code units · body checksum FNV-1a-32 `35ea38d7` · direct curated source: no.

- ¶2: Added six draft declarations: shiftOccurrence, shiftOccurrence_term, peiffer_move_occurrence, minimalExpression_of_equal_value_length, minimalExpression_move_pair, minimal_rankHeight_no_separated_merge_pair. Moving y across an intervening block m changes its based conjugator v to eval(m)*v and preserves the product, number of occurrences, sign and rank. Thus in a minimum-cardin […]

## 59. Descending rank-profile minimality

[Comment 7216119619](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216119619) · 1343 UTF-16 code units · body checksum FNV-1a-32 `87c9b060` · direct curated source: no.

- ¶2: Local paranoid run 45982969169 completed successfully: all 258 audited local declarations and transitive dependencies accepted by all six bundled kernels, with permitted axioms only. Geometry run 45982969094 passed the ordinary strict 54-name audit and is running the six-kernel replay. New draft in 7ce21a1: exists_descending_count_min (finite descending lexicographic minimizati […]

## 60. Graded replacements modulo earlier ranks

[Comment 7216248304](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216248304) · 1388 UTF-16 code units · body checksum FNV-1a-32 `fa5cdb9f` · direct curated source: no.

- ¶2: Both paranoid runs on a9d211f passed: 258 local +54 geometry declarations accepted by all six kernels. The e578efd local run also passed; geometry 45983717504 passed ordinary strict audit of all 68 declarations and is doing paranoid replay. New draft in 24fa8c0: liftRankOccurrence, liftRankOccurrence_term/evaluation, rankCount_liftRankOccurrence_zero, exists_lowerRank_filling,  […]

## 61. Same-rank separated merger modulo preceding relations

[Comment 7216323199](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216323199) · 1252 UTF-16 code units · body checksum FNV-1a-32 `6b8ed2f4` · direct curated source: no.

- ¶2: Added rankCount_singleton and rankMinimal_no_separated_merge_mod_lower (e7e1ffc, audit 55804f3, simplification 1e23017). If a rank-minimal expression contains two positive rank-j occurrences of heights k,l based at u,v separated by block m, and (u*a^k)^(-1)*(eval(m)*v) belongs to the lower stage N_j, then replacing the pair with one rank-j occurrence of height k+l based at u, r […]

## 62. Nonabelian boundary theorem for lower-rank regions

[Comment 7216361606](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216361606) · 1457 UTF-16 code units · body checksum FNV-1a-32 `7cd29ff1` · direct curated source: no.

- ¶2: Moved from purely algebraic merge conditions to the actual ribbon boundary theorem already present in the pinned Small-Groups library, SmallPresentation.SmallCancellationGeometryBoundaryTheorem. Added seven draft declarations in ed63c0d and 201a534: signedLetterValue_reverse, rawWord_eval_prod, ribbon_boundary_mem_normal, rotated_word_mem_normal, lowerRank_rotated_row_mem, lowe […]

## 63. Actual connected component restriction

[Comment 7216455197](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216455197) · 1378 UTF-16 code units · body checksum FNV-1a-32 `c10f911b` · direct curated source: no.

- ¶2: Added component_vertex_read, component_boundary_mem_normal, boundaryComponent_read (f7950d5; audit e9ccb4e). Restriction to the actual connected component preserves the ordered vertex-boundary word under Subtype.val, and the upstream component sphere theorem supplies the Euler equality needed for the nonabelian boundary theorem. The marked component consequently reads exactly i […]

## 64. Exact vertex-cut intervals and separated component boundary

[Comment 7216506723](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216506723) · 1520 UTF-16 code units · body checksum FNV-1a-32 `85c8d9eb` · direct curated source: no.

- ¶2: Added three draft declarations in 02dca5f, audited in b75fcb8: vertexCut_interval_read, vertexCut_comm, vertexCut_separated_boundary_mem. Reuse SmallCancellationGeometryCorridorCuts.vertexCut_preserves_euler from the already pinned Small-Groups revision. A walk from a to the predecessor c of b, with no earlier arrival at either cut corner and distinct departures, becomes a clos […]

## 65. Two-boundary region from cuts and actual edge splicing

[Comment 7216551766](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216551766) · 1447 UTF-16 code units · body checksum FNV-1a-32 `4487790c` · direct curated source: no.

- ¶2: Added edgeSplice_vertex_read, edgeSplice_boundary_mem_normal, refined_two_boundary_region_mem (d35d44b; audit 623d0bc). A finite SplitRefinement of the original rotation preserves Euler equality by the existing pinned library. If two resulting boundary vertices are joined by an actual edge and are distinct, edgeSplice joins their literal based readings by concatenation and pres […]

## 66. Construct actual two-vertex cuts and prescribe the isolated interval

[Comment 7216595332](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216595332) · 1436 UTF-16 code units · body checksum FNV-1a-32 `6a51b690` · direct curated source: no.

- ¶2: Added vertexCut_partition, vertexCut_other_vertex_read, exists_two_vertex_cut_refinement (c8b1249) and vertexCut_prescribed_interval (5138af2), audited in f42dc9a. Instead of assuming coverage by two new vertex words, vertexCut_partition derives the exact concatenation using the inverse switch and the existing cycleBoundary_cutAt_merge theorem. Cutting at two pairs of corners o […]

## 67. Interior relations from actual rank labels

[Comment 7216670353](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216670353) · 1345 UTF-16 code units · body checksum FNV-1a-32 `3306c248` · direct curated source: no.

- ¶2: Added five draft declarations in 72d33f0 and 9e8563f: ribbon_vertex_mem_sameCycle, boundaryRibbon_vertex_mem_of_label, rankRibbon_lower_vertex_mem, refined_vertex_read_of_agreement, rankRibbon_refined_two_boundary_mem. The quotient-valued cycle-product theorem gives normal-subgroup membership independently of the corner. An actual disc with label (i,k), i<j, therefore reads a r […]

## 68. Protect lower-rank vertices throughout cuts; compilation

[Comment 7216757920](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216757920) · 1488 UTF-16 code units · body checksum FNV-1a-32 `714a573e` · direct curated source: no.

- ¶2: Local run 45987557317 passed all six kernels for 258 names. Geometry 45987557324 failed building upstream RelativeMetric: prior compatibility patch wrongly removed omega along with the linted all_goals wrapper; one arithmetic case actually needs omega. Corrected in 9f6a8a2 by using `cases ... <;> simp_all <;> omega`, preserving proof obligation and strict audit. New geometry 45 […]

## 69. Canonical lower-rank regions and exclusion of singleton outlets

[Comment 7216842808](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216842808) · 1628 UTF-16 code units · body checksum FNV-1a-32 `6d2b9d19` · direct curated source: no.

- ¶2: Geometry run 45988057865 built the upstream dependency successfully after the corrected simp_all <;> omega patch. It reached our proof and found one dependent getElem rewrite error at boundaryRibbon_vertex_mem_of_label. Replaced rw at hi with simpa only [discOccurrence_at] using hi in cb63a19; descendants had synthetic sorryAx in failed run only. Added fixed_vertex_read_singlet […]

## 70. Direct formalization of Guba Lemma 23, pp. 258–259

[Comment 7216951747](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7216951747) · 1540 UTF-16 code units · body checksum FNV-1a-32 `acae0b7e` · direct curated source: no.

- ¶2: Source: https://doi.org/10.1070/IM1987v029n02ABEH000969 (English translation, Lemma 23 and constants on p.234). The target is the estimate for EVERY cell of a minimal diagram, not merely a large-cell existence estimate. Original proof removes the cell and uses lower-type Lemmas 20,25,22 (annular coverage), 3 (internal contiguity bounds), 1 (connectors), 21 (transfer). Lemma 21  […]

## 71. Change of strategy: close the actual Guba induction obligations

[Comment 7223811904](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7223811904) · 2307 UTF-16 code units · body checksum FNV-1a-32 `756a455a` · direct curated source: no.

- ¶3: The dependencies are not a linear chain 21 → 22 → 23. Lemma 21 uses 20/12 for a theta-cell, 3/4 for rank and contiguity restrictions, 1 for connector lengths, 40 in smaller rank, and 21/23 in smaller type. Lemma 22 needs 19, the preferred disjoint contiguity system and multiplicity bounds, then 21, 1 and 13 for pruning. Lemma 23 removes a designated cell, needs a regular annulu […]
- ¶4: Current focus, in order: - [ ] A. Actual cell deletion: identify two boundary cycles, establish regularity, retain minimality and strict decrease of type. Algebraic minimality/type substep drafted as `guba23_delete_cell_minimal_type` (3f64865; audit 5300947); not yet compiled. This is a based Peiffer identity, not a proof of existence of the regular annulus. - [ ] B. Realize cu […]
- ¶5: Existing arithmetic assembly of Lemma 23 and lexicographic type induction should be reused; no new speculative standalone period estimates. CI gates each step. The original problem is solved in the literature; our formal proof remains incomplete.

## 72. Full Guba-type direct splice (draft, CI pending)

[Comment 7227573827](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227573827) · 2002 UTF-16 code units · body checksum FNV-1a-32 `a1268dac` · direct curated source: no.

- ¶2: Commit [70567289](https://github.com/555tery/quandle-orbit-series/commit/70567289e474ebc5a14f78e302de561a565137bd) addresses a compatibility gap: the earlier direct long-side surgery uses `RankMinimalExpression`, whereas the final one-dart criterion uses `GubaTypeMinimalExpression`. Count-only minimality cannot be inferred from full-type minimality.
- ¶3: New chain: `gubaTypeMinimal_no_omitted_index_above` → `ribbon_gubaTypeMinimal_no_indexed_replacement` → `guba23_gubaTypeMinimal_no_same_rank_height_splice` → `guba23_no_heavy_direct_long_side_walks_full_type` → `guba23_no_heavy_direct_long_side_cuts_full_type`. For an omitted original cell of rank j, retain only coordinates ≥ 2j+1 in the comparison. An injectively indexed repla […]
- ¶4: Static source/audit check: 518 geometry declarations and exactly 518 distinct `#print axioms` entries; no missing entries and no explicit proof holes or new axioms in the addition. This is not a successful Lean check. Geometry [run 46064074112](https://github.com/555tery/quandle-orbit-series/actions/runs/46064074112) pending at last observation; reduction [46064074131](https:// […]

## 73. Actual direct block-pair extraction, perimeter/54 (draft)

[Comment 7227683995](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227683995) · 2077 UTF-16 code units · body checksum FNV-1a-32 `95ce6e5b` · direct curated source: no.

- ¶2: Commits ba657ab, 6eee38a, 8afdd4c, followed by CI fixes 04e7a71. Instead of assuming that a long direct strip stays in the long conjugator sides, cut it at the seams of BOTH actual cells. The seam on the reverse traversal is pulled back as edge(rotation d); both pullbacks are injective. A strip splits into at most 4+4+1=9 intervals, and the heaviest stays within one literal blo […]

## 74. Eliminate light blocks on BOTH sides; signed long/long alignment (draft)

[Comment 7227759331](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227759331) · 1809 UTF-16 code units · body checksum FNV-1a-32 `5a1e210d` · direct curated source: no.

- ¶2: 06642c9 and dfebb84. The extracted direct interval I satisfies P_first ≤ 54|I|, not a symmetric lower bound relative to both cell perimeters. For a pure-a factor in any block of the first cell, the bounds are ≤4 in either X side, <|C| in C^k (including negative k, using periodicity and a bad period's b-letter), or ≤|k| in a^-k. Each is strictly below P_first/54 by the actual ch […]
- ¶3: `activeLongWord_paired_signed_factor_alignment` handles the long/long case in both orientations at once: equal inverse readings force opposite signs, and a heavy factor relative to the FIRST long side forces equal rank and exact equal positive-word prefix/suffix. It uses the min overlap estimate via min≤first, not a false symmetric weight assumption. Next connect this aligned l […]

## 75. Actual long/long splice and strict self-loop descent (draft)

[Comment 7227872727](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227872727) · 2259 UTF-16 code units · body checksum FNV-1a-32 `6a274ae0` · direct curated source: no.

- ¶2: Commits a663cee, c7f5199, 54702a5. `guba23_no_heavy_actual_opposite_long_blocks` extracts the exact positive and negative cuts, paired signed factor, conjugating prefix walks (through the existing cuts lemma), and rank-height labels directly from the indexed four-block dart certificates. Its conclusion is the full-type contradiction for DISTINCT cells with a sufficiently heavy  […]
- ¶3: Self-pair case: `spherical_loop_separating_cut` proves that the cut at rotation(c) and edge(c) separates their components (the preceding darts lie in the same face cycle). `gubaType_separating_interior_subfilling` extracts the actual root-free side's exact filling, omits the cut cell's occurrence index, and proves strict full-type descent even if retained ranks are arbitrary. T […]
- ¶4: Known CI: 46064880502 found recursion-depth and dependent rewriting / reverse-Nodup errors; patched in a663cee (as well as the seam fixes already in 06642c9). 46065408840 failed during installation before compiling geometry, not a Lean rejection of the latest theorem. Isolated reduction 46065894509 passed. Geometry 46065894496 still in progress, latest geometry 46066126600 pend […]

## 76. Exact loop-cut boundary powers (draft) and latest CI repairs

[Comment 7227949802](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7227949802) · 1907 UTF-16 code units · body checksum FNV-1a-32 `5baae2be` · direct curated source: no.

- ¶2: Commits a2db683 and 1e5244a. `ribbon_loop_literal_cut` rebases the original traversal L,c,M,edge(c),N at rotation(c), and cuts it into the literal intervals M and edge(c),N,L,c. `ribbon_aligned_loop_cut_values` computes their group values S C^k S^-1 and P^-1 a^-k P from the exact aligned prefix/suffix readings. `separating_cut_has_root_free_side` picks a component not containin […]
- ¶3: CI 46065894496 reached geometry elaboration: signed long-factor alignment and full-type same-rank splice printed only propext, Classical.choice, Quot.sound; remaining errors were two elaboration-depth errors at rank-label expression, last alternative of four-block membership, and omega treating definitional-equal ribbon perimeters as different atoms. Fixed by a local maxRecDept […]

## 77. Minimal unconjugated power filling: exact induction interface; CI repair

[Comment 7228062634](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228062634) · 1904 UTF-16 code units · body checksum FNV-1a-32 `1dd53c75` · direct curated source: no.

- ¶3: Rechecked Guba 1987, Lemma 20(b) (p.255–256) and Lemmas 24(b),25: the appropriate induction is on tame/smooth contours of strictly smaller type, not a claim that a≠1 already implies all powers survive. `gubaTypeMinimal_exists_below_type` extends the verified rank-count minimization to the full flattened rank/height type using existing descending_count_trans. `peiffer_shift_eval […]

## 78. Close self-loop branch by simultaneous minimal power counterexample (draft)

[Comment 7228122473](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228122473) · 2054 UTF-16 code units · body checksum FNV-1a-32 `22b73de1` · direct curated source: no.

- ¶2: Commits bae95e0, 38d24c1, 978646d. `activeLongWord_aligned_raw_cuts` identifies the GIVEN positive/negative prefixes and suffixes, not just some occurrence of the common factor. `gubaType_actual_self_long_pair_minimal_power_filling` derives the literal aligned-loop cuts directly from the same cell's four-block certificate. New alternative induction: for fixed n choose least ful […]
- ¶3: CI 46067338820 reached geometry compilation: literal loop cut and downstream exact cut package printed standard axioms; remaining 6 errors were maximum recursion depth in distinct-cell actual block integration (even with local maxRecDepth increase). 978646d uses explicit list bounds for dependent projections and congrArg Fin.val instead of rewriting huge dependent terms. Latest […]

## 79. General coefficient-power exterior extraction (draft)

[Comment 7228198268](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228198268) · 2054 UTF-16 code units · body checksum FNV-1a-32 `bb361687` · direct curated source: no.

- ¶2: Commits 36ed25a, 107f228, 639f5e6. `guba_cyclic_boundary_no_monogons` generalizes the already checked one-dart argument to an arbitrary cyclically reduced exterior. `guba_actual_single_block_pair_cyclic_exterior` extracts a genuine paired factor of weight >= P/54 from the low-end interior cell. Its partner is either a four-block interior cell or a literal factor of the original […]
- ¶3: CI 46067749140 (job 140737491705, older bae95e0) reports standard axioms for `activeLongWord_aligned_raw_cuts`, `gubaTypeMinimal_exists_below_type`, `peiffer_shift_evaluation`. It failed on the previous dependent projection recursion errors (978646d addresses these, but has not had a completed run), the shift-coordinate singleton proof (rfl not definitional), and explicit heigh […]

## 80. Exterior a-power branch: literal exclusion (draft)

[Comment 7228290074](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228290074) · 1061 UTF-16 code units · body checksum FNV-1a-32 `c488c19f` · direct curated source: no.

- ¶2: Commit [260cd0c](https://github.com/555tery/quandle-orbit-series/commit/260cd0c2cde1f117bf1f0bbebcccbbd80d5752ea) adds `gubaPowerBoundary_nonpure_exterior_period` and its `#print axioms` entry. A literal non-pure-a factor of the exterior of a GubaPowerBoundary cannot occur in an a-power: cyclic reduction identifies its exact raw word, and `light_block_pure_a` plus infix members […]

## 81. Arbitrary-cut cross-rank periodic overlaps (draft)

[Comment 7228375919](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228375919) · 1182 UTF-16 code units · body checksum FNV-1a-32 `96088d0c` · direct curated source: no.

- ¶2: Commits 630b3b3 and 3e71c39. `rawNatPow_factor_rotated_prefix` rotates the period at the actual starting corner, and `rawNatPow_factor_short_or_period` removes the full-prefix premise from the earlier Fine–Wilf estimate. `distinct_rank_arbitrary_period_factor_weight` obtains |z|_w ≤ 2 max(|C_i|_w, |C_j|_w) for a factor of arbitrary signed powers of two distinct selected ranks.  […]

## 82. First power failure: exact localization of the no-top-cell obstruction (draft)

[Comment 7228417797](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228417797) · 1457 UTF-16 code units · body checksum FNV-1a-32 `04671aef` · direct curated source: no.

- ¶2: Commits da9692c and 065d15f. `heightRelator_power_mem_iff` and `guba_selected_power_mem_iff` prove C_i^k ∈ N_n iff a^k ∈ N_n whenever i<n, using the actual height relation and quotient cancellation, with no torsion or root assumptions. `gubaPowerBoundary_failure_iff` shows the simultaneous family fails iff some nonzero a-power fails at the same stage. `exists_guba_first_power_f […]

## 83. Mixed long–periodic overlap via shifted self-overlap (draft)

[Comment 7228461952](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228461952) · 1278 UTF-16 code units · body checksum FNV-1a-32 `f9ed9c91` · direct curated source: no.

- ¶2: Commits af5acc4, cf4ea79, 5b6454a. New quantitative idea: if z has a full period v as prefix, write z=v t. Periodicity gives t as a prefix of z, hence t appears twice in the same actual long word with prefix lengths differing by |v|>0. Existing activeLongWord_overlap_bound implies K (|z|_w−|v|_w) ≤ |X_i|_w with K=240·10^17 (truncated difference). Arbitrary factor rotation handl […]

## 84. Mixed overlaps light at the larger rank, independently of side type (draft)

[Comment 7228498613](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228498613) · 1355 UTF-16 code units · body checksum FNV-1a-32 `0a063f2e` · direct curated source: no.

- ¶2: Commit 45d3130 adds `guba_selected_period_weight_mono` directly in actual Guba states, `guba_activeLongWord_weight_mono` (long-word weight is a fixed affine function of monotone stored prefix weight), the signed shifted-overlap bound, and `guba_mixed_factor_not_heavy_at_dominating_rank` / `guba_mixed_factor_light_at_larger_rank`. For z common to signed X_i and repetitions of a  […]

## 85. Refined planar charge for rank compression (draft)

[Comment 7228645093](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228645093) · 1474 UTF-16 code units · body checksum FNV-1a-32 `e11d47c8` · direct curated source: no.

- ¶2: Commits 59e38ca and 0a09547. Let H retained vertices (including exterior), L lower-region vertices, with no edges between lower vertices. For a connected spherical ribbon without monogons, write h,l for the counts of nonbigon departures at high/low vertices. Each bigon has two darts; every nonbigon face has at least two retained darts by independence. Charge one per bigon dart  […]

## 86. CI follow-up (correction to preceding status)

[Comment 7228658561](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228658561) · 946 UTF-16 code units · body checksum FNV-1a-32 `6a64b564` · direct curated source: no.

- ¶2: Runs became visible: latest at 0a09547 geometry 46071735979 pending, reduction 46071735958 pending; prior 45d3130 reduction 46070670486 succeeded, geometry 46070670403 failed during elaboration. Job 140746693487 nevertheless printed only standard axioms for activeLongWord_periodic_prefix_bound, among other independently elaborated declarations. Commit 1f92d09 repairs logged dep […]

## 87. Compression: monogons and zero-end lower regions (draft)

[Comment 7228765614](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228765614) · 1406 UTF-16 code units · body checksum FNV-1a-32 `a4f34b91` · direct curated source: no.

- ¶2: Commits c5f2dee and 2734632 add `compressed_peripheral_rotation` (equality of all based preserved boundary lists forces f∘rotation_Q = rotation_P∘f on retained darts), `compressed_no_monogons` and `exists_monogon_free_internal_edge_compression`. A monogon has edge(d)=rotation(d): at a low vertex it contradicts independence, at a retained vertex it lifts to an original monogon.  […]

## 88. CI 46071837926 subsequently finished failure. Job 140751316885 shows remaining explicit max metavariables, quotient coercion vs mk' rewriting, face simplifier unfolding and card_sdiff API errors in the Euler charge, plus self-pair

[Comment 7228773496](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228773496) · 513 UTF-16 code units · body checksum FNV-1a-32 `23a3d9b7` · direct curated source: no.

- ¶1: CI 46071837926 subsequently finished failure. Job 140751316885 shows remaining explicit max metavariables, quotient coercion vs mk' rewriting, face simplifier unfolding and card_sdiff API errors in the Euler charge, plus self-pair recursion depth. Commit 1cfe9b5 addresses these with typed max inequalities, explicit quotient map goals, restricted simp, current card_sdiff syntax, […]

## 89. One-end compressed region: entire opposite interval (draft)

[Comment 7228814399](https://github.com/555tery/quandle-orbit-series/issues/70#issuecomment-7228814399) · 1449 UTF-16 code units · body checksum FNV-1a-32 `ef298edf` · direct curated source: no.

- ¶2: Commits 541c3c4 and a479718. `ribbon_one_end_unique` extracts the unique nonbigon departure e; `ribbon_one_end_whole_opposite_walk` bases the whole boundary at rotation(e), so all darts except the final e are bigon departures. The reversed paired list is a genuine consecutive opposite walk. `ribbon_one_end_single_neighbour` shows all outlets touch one retained vertex; `ribbon_o […]

---

Mechanical scan totals: 89 comments; 202488 UTF-16 code units; 391 nonempty text blocks outside code fences; 41 subordinate headings; 203 candidate excerpts. No mathematical correctness, completeness of extraction, or novelty claim.
