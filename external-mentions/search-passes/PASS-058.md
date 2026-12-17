# PASS-058 — fresh proposal reviews and source-level incorporation of earlier contributions

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Confirmed PASS-057 saved and PASS-058 next. Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and PASS-057, relevant excerpts of PASS-049, EXT-014, EXT-017, EXT-019 and SEC-006. Baseline 72 records, 14 research-use groups / 13 external identifiers. Shifted to exact proposal timelines and actual source incorporation, particularly older sequence, finite-field and algebraic contributions. Repeat public broad search only to check new indexing and attempt multilingual discovery.

## Public web and catalogues

Submitted fast queries:
- "Pokulevskii" "quandle" "stabilization" -site:github.com -site:hexagonmath.org -site:aixiv.online (30 days)
- "555tery" "Kauffman" "biquandle" -site:github.com (30 days)
- "555tery" "Erdős" "142" "six" -site:github.com -site:teorth.github.io (7 days)
- "quandle-orbit-series" "Lean" -site:github.com -site:github.io (30 days)
- "Pokulevskii" "Pell" "redutividade" OR "reductividad" OR "Reduktivität" (30 days)
- "Danil Pokulevskii" site:mathoverflow.net OR site:mathnet.ru OR site:zbmath.org OR site:hal.science
- "A002067" "minimal period" "Carlitz" "555tery"
- "A002067" "minimal period" "Carlitz" 2026
- "A081556" "5/4" factorial "52"
- "555tery" "jswiergo" mathematics (7 days)

Returned previously indexed aiXiv Q5.7 and Q5.25 cards, Correia tree-recognition card, Hexagon listings, unrelated arXiv/SciRate lists, GigaLean, and the known Gitwal self-announcement mirror. [aiXiv Q5.25](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25) indexed text continues to say no independent check. [Cairn C-58](https://cairn-commons.com/claims/C-58) returned an older cached text showing zero reviews and the toolchain failure; do not overwrite the already documented later review evidence in EXT-003/040/041 on that basis. [OEIS A081556](https://oeis.org/A081556) indexed text (crawl stated two months ago) retains Hickerson's question; direct opens of A081556 and A002067 failed. Sequence Machine returned unrelated formula matches to short initial sequences, and OEIS adjacent records; no evidence of use of our infinite family. No new public-web mathematical attribution confirmed; domain-filtered queries are not exhaustive database searches.

## Direct proposal timelines and source checks

Fetched normalized PR review/comment timelines in lefttosolve2/open-math-agents: 142591 (6 returned), 135401 (7), 157329 (5), 149647 (5), 155507 (12), 89769 (5), 89784 (5), 101836 (6). Examined new external reviews and compared scope with existing evidence. Fetched actual PR metadata/diffs for 142591, 135401, 157329, 149647: all open and unmerged. Fetched exact changed filenames and pinned JSON source for 142591 and 157329, and head commit metadata. Checked prior local registry code matches for 59070f9 (PASS-049 already records it), 1270a59 (none returned), 6382910387 (none returned). No claims about unindexed references.

### EXT-014 — sequence periods
- **Additional proposal attribution and finite check (PASS-058, observed 2026-12-17):** [wangjinyuan's pinned proposal JSON, line 5](https://github.com/wangjinyuan/open-math-agents/blob/1270a59ac8cdfea18785b766fafc2852c65a9237/content/proposals/a002067-exact-periods-mod-primes.json#L5) (blob 46c36e90d35986f0ddf1fe60d9ff76b96a3de9c5; revision 30 November 11:26:06 UTC) explicitly credits 555tery's self-contained minimality argument and stronger scalar-shift classification, distinguishing Carlitz's earlier periodicity congruence. It calls for appropriate credit if a later Lean proof uses that argument; PR remains open and unmerged. [jswiergo's new review, 17 December 00:30:28 UTC](https://github.com/lefttosolve2/open-math-agents/pull/142591#pullrequestreview-6382910387) reports computing the sequence modulo p through a finite window n<12p² and finding periods 1,8,3,10,24 for p=3,5,7,11,13, respectively, in agreement with the proposal. This is a finite computational consistency check, not an audit of our general argument, and does not explicitly name us. Earlier sturdy4days review is stronger. No independent replay here. Same evidence group, no new downstream theorem or additional count.


### EXT-019 — literature incorporation
- **Actual incorporation of literature corrections (PASS-058, checked 2026-12-17):** [Justin Lyson's commit 59070f9](https://github.com/justinlyson/open-math-agents/commit/59070f9db88fa173ef55be52d1aeee5809864323), dated 30 November 19:54:34 UTC, explicitly describes adding k=2 and ternary partial results from the literature review. [Pinned JSON, line 5](https://github.com/justinlyson/open-math-agents/blob/59070f9db88fa173ef55be52d1aeee5809864323/content/proposals/kasa-de-bruijn-hamiltonian-cycles.json#L5), blob 909a3891423c9474c9f5c1548ec5481c8f2af707, incorporates all four references and the ternary correction proposed in [our earlier review](https://github.com/lefttosolve2/open-math-agents/pull/157329#issuecomment-7288146050) at 18:38:21 UTC and promised in the author's response at 19:52:28. The proposal describes an independent literature review, but does not name our account or include our companion-map argument. This is implementation of the acknowledged literature contribution, not use of our alternative finite-field proof. The same revision was screened in PASS-049 for mathematical adoption; this is a narrower documentary clarification, not a new publication or a new group. PR remains open and unmerged. [jswiergo's 17 December review](https://github.com/lefttosolve2/open-math-agents/pull/157329#pullrequestreview-6382891057) reports DFS checks of (q,k)=(3,2),(3,3),(4,2), not our general construction, and does not establish a dependency. No replay or manuscript audit.


### Other new review events: no new proof reuse

- [A081556, jswiergo, 16 December 22:58:08 UTC](https://github.com/lefttosolve2/open-math-agents/pull/135401#pullrequestreview-6381924627): checks even n through 60, finding n=24 as the exception in 4..60. Does not test our family n=2^t+52 for t>=10, nor the liminf inequality. The proposal diff itself credits its proposer TKainZero's finite n=1076 disproof and other finite examples, not our general construction. Do not attribute the original finite yes/no answer to us. Existing EXT-017 independent general review remains the stronger evidence.
- [PeerSwap, jswiergo, 17 December 00:41:48 UTC](https://github.com/lefttosolve2/open-math-agents/pull/149647#pullrequestreview-6383034377): elementary qualitative convergence via symmetric irreducible interchange process and total-variation contraction. This is not a new quantitative bound, and does not address our dense-graph correction or exact K_{m,m} observable-specific estimate. EXT-018 remains acknowledgment.
- [Rigid biquandles](https://github.com/lefttosolve2/open-math-agents/pull/89769#pullrequestreview-6382373228), 16 December 23:38:24 UTC; [skew braces](https://github.com/lefttosolve2/open-math-agents/pull/89784#pullrequestreview-6383164763), 17 December 00:53:38 UTC; [metabelian Burnside](https://github.com/lefttosolve2/open-math-agents/pull/101836#pullrequestreview-6382371738), 16 December 23:38:18 UTC: jswiergo approves source fidelity of the problem statements only. No verification of our constructions or order computation, and no new mathematical attribution. EXT-029/031/032 unchanged.
- Degree-28 discrepancy PR 155507 returned the known alchemist2014 closure, exact replay and conditional asymptotic discussion already in EXT-015; no new reply in returned timeline.

## Outcome

Supplemented EXT-014 and EXT-019 with source-level evidence. No new independent research-use group, citation group or reclassification. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. New finite check and older proposal incorporation kept within stable existing records. Limits: direct OEIS access failed; cached Cairn text may be stale; limited web/code indexing, selected proposal timelines, no recursive proof audit or independent Lean/numerical replay. No exhaustive coverage claim.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
