# Mathematical Research Portfolio

Research manuscripts and working notes by **Danil Pokulevskii** (Novosibirsk State Technical University, Novosibirsk, Russia; [@555tery](https://github.com/555tery), 555tery@gmail.com).

The repository started with quandle orbit series and has grown into a broader mathematical research portfolio. It now includes work in algebra, knot theory, graph theory, combinatorics, number theory, and computational mathematics. The repository keeps its original name so existing links continue to work.

## Where to start

- [Results index](RESULTS_INDEX.md): category definitions, inventory counts and navigation to separate statement files [S+](RESULTS_INDEX_S_PLUS.md), [S](RESULTS_INDEX_S.md), [A](RESULTS_INDEX_A.md), [B](RESULTS_INDEX_B.md), [C](RESULTS_INDEX_C.md), [D](RESULTS_INDEX_D.md) and [E](RESULTS_INDEX_E.md), with evidence labels and proof/source links.
- **[28 December research intake](research/index-intake/2026-12-28/README.md)**: 864 records initially placed in C, with [source coverage of all 138 issues and 1979 comments](research/index-intake/2026-12-28/SOURCE_MAP.tsv); novelty and significance have not been adjudicated. Old IDs remain intact.
- [Deep S/S+ review](audit/s-tier-review/README.md): individual research of novelty and mathematical significance.
- [Category C consilia](audit/category-c-consilia/README.md): independent novelty/significance comparisons and current classifications.
- [Research issues](https://github.com/555tery/quandle-orbit-series/issues): problem statements, proof attempts, counterexamples, experiments, and open steps.
- [Audit ledger](RESULTS_AUDIT.md) and [dependencies between results](RESULTS_SUBSUMPTIONS.md): context for interpreting individual entries.
- [Lean 4 specifications](lean/README.md): formal problem statements and shared definitions from the repository’s initial snapshot. These files are not proofs of the research results.

## Manuscripts and source files

| Manuscript | Русский | English | Research thread |
|---|---|---|---|
| **BCNW Question 5.25: Unbounded orbit-series and reductivity indices of finite quandles** | [PDF](question-5-25/q525_preprint_ru.pdf) · [TeX](question-5-25/q525_preprint_ru.tex) | [PDF](question-5-25/q525_preprint_en.pdf) · [TeX](question-5-25/q525_preprint_en.tex) | [#14](https://github.com/555tery/quandle-orbit-series/issues/14) |
| **Q5.25: Elementary Pell-number and wreath-product constructions (Hexagon draft)** | — | [TeX](question-5-25/hexagon/main.tex) · [Publication package](question-5-25/hexagon/README.md) | [#14](https://github.com/555tery/quandle-orbit-series/issues/14) |
| **BCNW Question 5.7: Extensions of quandles with stabilizing orbit series** | [PDF](question-5-7/q57_preprint_ru.pdf) · [TeX](question-5-7/q57_preprint_ru.tex) | [PDF](question-5-7/q57_preprint_en.pdf) · [TeX](question-5-7/q57_preprint_en.tex) | [#13](https://github.com/555tery/quandle-orbit-series/issues/13) |
| **Additive Stabilization Bounds for Quandle Orbit Series and Group Towers (expanded manuscript)** | — | [TeX](stabilization-bounds/main.tex) · [Publication package](stabilization-bounds/README.md) | [#13](https://github.com/555tery/quandle-orbit-series/issues/13) · [#2](https://github.com/555tery/quandle-orbit-series/issues/2) · [#6](https://github.com/555tery/quandle-orbit-series/issues/6) |
| **Problem 28A: An explicit model of the free strong biquandle** | — | [PDF](problem-28a/free-biquandle.pdf) · [TeX](problem-28a/free-biquandle.tex) | [#64](https://github.com/555tery/quandle-orbit-series/issues/64) · [#55](https://github.com/555tery/quandle-orbit-series/issues/55) |

- **Q5.25.** Two finite families give negative answers to both boundedness questions: the orbit-series depth $j$ is unbounded at fixed local reductivity index $k=2$, and the reductivity index $i$ is unbounded at fixed $j=2$. The manuscript gives the NTT-based depth and orbit sizes and credits the earlier group-theoretic inputs. [Issue #14 also contains a self-contained $3\times3$ matrix construction with Pell-number depth and an elementary wreath-product proof of the second part](https://github.com/555tery/quandle-orbit-series/issues/14#issuecomment-7184606635). These alternatives are not yet incorporated into the linked manuscripts.
- **Q5.7.** For a surjective quandle map, the depth at a point is at most the sum of its depth in the full fibre and the depth of its image in the base. The bound is sharp. The paper proves extension closure for $\mathcal{OS}$ and gives a counterexample for $\mathcal{OS}_\omega$. See the [dependency map](REFERENCES_AND_DEPENDENCIES.md) for the relation to earlier BCNW versions and constructions.
- **Problem 28A.** The note constructs the free **strong** biquandle on any nonempty generating set, proves its universal property, and identifies its associated quandle as free. For finite generating sets it gives a decision procedure for equality of terms. “28A” is a local label for the first question in [Problem 28](https://www.impan.pl/shop/en/publication/transaction/download/product/86155#page=26); it does not cover the weak category or the other parts of the problem.

The two BCNW manuscripts use different source numberings: [arXiv v3](https://arxiv.org/abs/2004.10227v3) for Q5.25 and the [journal edition](https://doi.org/10.1016/j.jalgebra.2020.09.026) for Q5.7. The [reference and dependency map](REFERENCES_AND_DEPENDENCIES.md) records the exact inputs and source versions. The older Q5.25 notes are retained for comparison: Part 1 ([Markdown](PART_1_BOUND_J_BY_K.md), [PDF](PART_1_BOUND_J_BY_K.pdf)) and Part 2 ([Markdown](PART_2_BOUND_I_BY_J.md), [PDF](PART_2_BOUND_I_BY_J.pdf)).

## Research beyond the manuscripts

| Area | Selected research threads |
|---|---|
| **Quandles, knot theory, and braid representations** | [Profinite quandle reconstruction #1](https://github.com/555tery/quandle-orbit-series/issues/1); kernels of flat virtual braid representations [#43](https://github.com/555tery/quandle-orbit-series/issues/43) and [#44](https://github.com/555tery/quandle-orbit-series/issues/44). |
| **Group theory and skew braces** | [The finiteness of $B(2,5)$ #79](https://github.com/555tery/quandle-orbit-series/issues/79); [orders of metabelian Burnside groups #80](https://github.com/555tery/quandle-orbit-series/issues/80); counterexamples for left series and iterated residuals [#15](https://github.com/555tery/quandle-orbit-series/issues/15) and [#16](https://github.com/555tery/quandle-orbit-series/issues/16). |
| **Graphs and combinatorics** | [Fair traversal of Cayley graphs #98](https://github.com/555tery/quandle-orbit-series/issues/98); [face counts of random embeddings #102](https://github.com/555tery/quandle-orbit-series/issues/102); [the Lovász conjecture #103](https://github.com/555tery/quandle-orbit-series/issues/103); [Ramsey numbers of odd-linked double stars #106](https://github.com/555tery/quandle-orbit-series/issues/106). |
| **Number theory, analysis, and computational mathematics** | [Class-group 3-rank #107](https://github.com/555tery/quandle-orbit-series/issues/107); [Leech trees #108](https://github.com/555tery/quandle-orbit-series/issues/108); [Steiner systems #109](https://github.com/555tery/quandle-orbit-series/issues/109); [matrix multiplication tensor rank #110](https://github.com/555tery/quandle-orbit-series/issues/110); [single-wave obstacle reconstruction #93](https://github.com/555tery/quandle-orbit-series/issues/93). |

These links include open problems and partial progress, not just results. The [index](RESULTS_INDEX.md) distinguishes manuscript proofs, repository arguments, finite computational checks, conjectural steps, and results taken from earlier literature. An issue's GitHub status is not proof of correctness, peer review, or scientific priority.

## Build the manuscripts

The LaTeX sources are standalone, including their bibliographies. Use XeLaTeX or Tectonic. The orbit-series manuscripts use CMU fonts; the free-biquandle note uses Latin Modern.

~~~sh
tectonic question-5-25/q525_preprint_en.tex
tectonic question-5-7/q57_preprint_en.tex
tectonic problem-28a/free-biquandle.tex
~~~

The manuscripts are working drafts. Independent specialist feedback is welcome; see each text for its source and priority qualifications.

## Кратко по-русски

Это портфель математических исследований, а не только репозиторий по орбитальным рядам квандлов. Здесь собраны рукописи, аналитические результаты, вычислительные проверки и рабочие журналы по алгебре, теории узлов и групп, графам, комбинаторике и теории чисел. Для обзора начните с [индекса результатов](RESULTS_INDEX.md), для деталей переходите в связанные ишью.

В таблице выше собраны актуальные рукописи: две двуязычные работы о квандлах и англоязычная заметка о свободном сильном биквандле. Частичные результаты, вычислительные свидетельства и заимствованные из литературы теоремы отмечаются отдельно. Наличие рукописи или закрытого ишью не означает внешнего рецензирования или установленного приоритета.

## License and citation

Software and Lean formalizations are licensed under [Apache-2.0](LICENSE); original author-owned research prose, documentation and illustrations under [CC BY 4.0](LICENSES/CC-BY-4.0.txt), subject to existing file-specific terms and third-party/coauthor rights. See [LICENSING.md](LICENSING.md) and [CITATION.cff](CITATION.cff). Please cite the specific result and its authors when using mathematical results.
