# Potentially solved external problems — index

Updated 12 December 2026. This is a problem-oriented index, complementary to the [S-result index](RESULTS_INDEX_S.md) and [novelty audit](RESULTS_NOVELTY_AUDIT_2026-12-11.md). It starts with the external problems examined in the recent research discussion. It is not an exhaustive catalogue of the repository.

**Inclusion rule.** An entry needs an identifiable external formulation and a proof file that addresses its literal scope. A full mathematical argument in a repository draft is not independent peer review, machine certification, or proof of historical priority. Keep these questions separate. Do not count several equivalent formulations or immediate corollaries as independent discoveries. Use links to existing proof files rather than duplicating manuscripts.

## A. Full-scope answers with explicit mathematical arguments

All entries remain potential solutions for purposes of external review.

| External problem | Source and year | Repository result | Proposed answer | Proof / certificate | Priority and review |
|---|---|---|---|---|---|
| Carvalho, Question 3.3: stable image of an integer matrix | [arXiv:2306.12563v1, p. 7](https://arxiv.org/pdf/2306.12563#page=7), 2023; later [journal version](https://www.sciencedirect.com/science/article/abs/pii/S0021869324004800) | U-20261211-02 + spectral argument | Yes; exact integral kernel formula and terminating algorithm | [Question 3.3](research/potentially-solved/carvalho-question-3-3.md) | Complete draft proof; classical ingredients credited; priority and full journal comparison pending |
| Carvalho, Question 3.2: stable image for f.g. virtually abelian groups | [Same source, p. 7](https://arxiv.org/pdf/2306.12563#page=7), 2023 | U-20261211-02 + Q. 3.3 + affine reduction | Yes, compute generators and a coset description | [Question 3.2](research/potentially-solved/carvalho-question-3-2.md) | Complete draft proof in the source's effective model; priority pending |
| Bou-Rabee–Hooper, table conjecture for \(F_2/P_5\) | [The Extrinsic Primitive Torsion Problem, p. 2](https://arxiv.org/pdf/1708.02093v3#page=2), [AGT 2020](https://doi.org/10.2140/agt.2020.20.3329) | C-137 + non-virtual-solvability | No; explicit non-virtually-solvable quotient, even with the added commutator-power family | [Proof and exact matrix certificate](research/potentially-solved/bou-rabee-hooper-table-conjecture.md) | Exact replay passed; serious earlier Burau/lattice overlap; no first-solution claim |
| Bou-Rabee–Hooper, Question 1(b), including residually finite variant | [Same article, p. 1](https://arxiv.org/pdf/1708.02093v3#page=1), 2020 | Same strengthened C-137 | No, \(r=2,\ k=5\) (and multiples of 5) | [Question 1(b)](research/potentially-solved/bou-rabee-hooper-question-1b.md) | Full negative answer to universal assertion; shared witness, not independent discovery |
| Bou-Rabee–Hooper, Question 1(c), including residually finite variant | [Same article, p. 1](https://arxiv.org/pdf/1708.02093v3#page=1), 2020 | Same strengthened C-137 | No, \(r=2,\ k=5\) (and multiples of 5) | [Question 1(c)](research/potentially-solved/bou-rabee-hooper-question-1c.md) | Same priority caveat and witness |
| Jespers–Letourmy–Properzi–Trombetti–Van Antwerpen, unrestricted free skew-brace residual finiteness | [Introduction, arXiv:2606.27056v2](https://arxiv.org/html/2606.27056v2#S1), 2026 | Q-20, Q-21 | Yes, without right nilpotence | [Q-21 proof](research/free-skew-braces/Q-21-residual-finiteness.md), [LaTeX](research/free-skew-braces/Q-21-residual-finiteness.tex) | Complete draft; finite-table construction is an essential dependency; independent review and priority pending |
| Jespers et al., Question 3.9: injectivity of the unrestricted free solution | [§3.1, arXiv:2606.27056v2](https://arxiv.org/html/2606.27056v2#S3.SS1), 2026 | Q-38 | No, on every nonempty generator set | [Independent two-element proof](research/free-skew-braces/Q-38-free-YBE-injectivity.md), [LaTeX](research/free-skew-braces/Q-38-free-YBE-injectivity.tex) | Complete draft; independent of Q-21; priority pending |
| Jespers et al., group freeness question for unrestricted free skew braces | [Introduction](https://arxiv.org/html/2606.27056v2#S1), 2026 | Q-04/Q-21 and earlier free post-group theory | Yes, both underlying groups are free | [Q-21, Lemma 2](research/free-skew-braces/Q-21-residual-finiteness.md#3-from-a-table-to-a-free-skew-brace) | Prior-art answer / alternate proof; not an original discovery here |
| Jespers et al., Question 8.6: additive group of the free commutative radical ring | [§8, arXiv:2606.27056v2](https://arxiv.org/html/2606.27056v2#S8), 2026 | Separate coefficient argument in existing manuscript | Yes, free abelian | [Consolidated LaTeX, section “Free commutative radical rings (Question 8.6)”](research/free-skew-braces/free-braces-and-YBE.tex) | Included because an existing proof was located; classical Specker theorem credited; review and priority pending |
| Fenn–Ilyutko–Kauffman–Manturov, Problem 28A: explicit free biquandle; Lebed's biquandle request | [Problem 28, 2014](https://arxiv.org/abs/1409.2823); [Lebed, Busan 2017, slide 13](https://lebed.users.lmno.cnrs.fr/Lebed%20Busan.pdf#page=13) | Q-04 (related Q-21) | Explicit model of free strong biquandles and associated free quandle | [Existing LaTeX](problem-28a/free-biquandle.tex), [PDF](problem-28a/free-biquandle.pdf) | Complete draft in strong convention; these formulations overlap, not two independent discoveries; earlier adjunction/other constructions require attribution |

## B. Complete proof candidates in a specified category; do not extend their scope

| External problem | Scope actually covered by the draft | Proof | Remaining issue |
|---|---|---|---|
| Jespers et al., Conjecture (★), 2026 ([introduction](https://arxiv.org/html/2606.27056v2#S1)) | The full category of nondegenerate bijective set-theoretic YBE solutions, and separately its injective category. The unrestricted free object has a twisted free-rack model and a finite separation proof. | [Free YBE residual finiteness](research/free-skew-braces/free-YBE-residual-finiteness.md), [consolidated manuscript](research/free-skew-braces/free-braces-and-YBE.tex) | Candidate complete proof for these categories, dependent on Q-21 and the rack-twist lemmas; no assertion for every separately defined subvariety, or degenerate/nonbijective solutions |
| Victoria Lebed, describe free biracks (2017) | All nondegenerate bijective solutions in the strong birack convention, via \(S_X\times F(S_X)\) with the twisted free rack. Together with Q-04, this addresses both parts of the slide in the specified conventions. | [Free-rack construction and universal property](research/free-skew-braces/free-YBE-residual-finiteness.md#3-construction-of-the-free-solution), [free biquandle manuscript](problem-28a/free-biquandle.tex) | Same proof as the previous row; independent review, exact convention matching and priority audit required |

## C. Consequences, not extra independent problem counts

- Carvalho's virtually abelian extension of Theorem 4.7: the source itself explains after Corollary 4.11 (p. 12) that deciding stable-image membership supplies the extension. See [Question 3.2, Section 4](research/potentially-solved/carvalho-question-3-2.md#4-consequence-for-the-φ-spectrum).
- Decidable word problems and Hopficity of finitely generated free objects where residual finiteness has been established; see the linked YBE/brace manuscripts.
- C-137's extra family of commutator fifth powers is a strengthening of the matrix witness, not a resolution of the ordinary exponent-five Burnside problem.

## D. Related but not solved here

| External problem | Current status / research location |
|---|---|
| Joseph Van Name, [MathOverflow 320022](https://mathoverflow.net/questions/320022/is-the-variety-of-algebras-that-satisfy-the-yang-baxter-equation-generated-by-it), 2019 | Partial only: arbitrary two-operation YBE algebras include nonbijective and degenerate solutions. One-coordinate separation, polynomial models and possible routes recorded in [issue #120](https://github.com/555tery/quandle-orbit-series/issues/120). The positive-signature conservativity of the nondegenerate category is not established. |
| Zelmanov's characteristic-polynomial conjecture | Do not count as solved: the original formulation/rank restrictions and prior literature need verification. C-137 is rank two; a naive extension to higher ranks fails. |
| Li–Nasybullov–Yan, Conjecture 1 (2026) | Substantial classes, not an arbitrary-height full proof; [issue #117](https://github.com/555tery/quandle-orbit-series/issues/117). |
| Jespers et al., Nielsen–Schreier for skew braces | Not solved. Ordinary group freeness of both laws does not give a common free brace basis for subbraces. |
| Bou-Rabee–Hooper, Question 1(d), separate table conjecture for \(k\ge6\), intrinsic Question 2 | Not solved by C-137. |

## Maintenance

Add the external citation, exact scope and proof file before promoting a new problem into A or B. Reclassify on a mathematical counterexample, scope mismatch, or earlier equivalent theorem. Record external review and historical priority separately. All proofs prepared or consolidated through AI-assisted research; no independent refereeing is implied.
