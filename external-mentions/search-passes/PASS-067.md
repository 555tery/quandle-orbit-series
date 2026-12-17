# PASS-067 — fresh archive-qualified search and commit-message backlinks

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Confirmed previous PASS-066 saved. Read EXTERNAL_MENTIONS.md (classification/counts), MAINTENANCE.md, SEARCH_LOG.md tail, PASS-065, PASS-066 and SEC-008. Baseline 73 records, 14 research-use groups / 13 identifiers. Continued user-requested direct public internet searches for the three Hexagon papers without Undermind. New emphasis on commit-message search, Russian-language queries, domain-filtered recent arXiv and scholarly/social discussion searches. Repeated archive-qualified queries only for fresh index results.

## Web queries actually executed

Slow batch (3-day recency for first three):
- "2612.01373" "quandle" -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com
- "2612.02112" "reductivity" -site:hexagonmath.org -site:aixiv.online
- "2612.02511" "biquandle" -site:hexagonmath.org -site:aixiv.online
- "Danil Pokulevskii" "quandle" bibliography -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com

Returned own Hexagon papers and lists, known aiXiv first and second abstracts and BCNW problem pages, and the known Donahue archive README. The exclusion operators did not fully exclude own/known domains.

Fast batch:
- "Biquandles and switch algebras" "Pokulevskii" after:2026-12-15 (3-day recency)
- "Pokulevskii" "quandle" site:mathfell.com
- "Pokulevskii" "quandle" site:proofatlas.ai OR site:openproofnetwork.org OR site:delphi.science
- "aixiv.online/abs/2612.05790" -site:aixiv.online
- "aixiv.online/abs/2612.05045" -site:aixiv.online

Returned Hexagon December list page 11 with our third paper. Direct open attempts at https://aixiv.online/abs/2612.05790 and https://aiproofwatch.com/problems/quandle-orbit-series-extensions both returned explicit tool access errors.

Slow follow-up:
- "Pokulevskii" "quandle" "cited" -site:hexagonmath.org -site:aixiv.online
- "Покулевский" "квандлы" "2026"
- "Pokulevskii" "quandle" site:scholar.google.com OR site:semanticscholar.org OR site:researchgate.net
- "pokulevskii2026additive" -site:aiproofwatch.com
- "Biquandles and switch algebras" site:aixiv.online

Returned own paper metadata and PDF snippets (no PDF analysis undertaken), known AI Proof Watch and aiXiv records, and unrelated F. G. Korablev 2021 MathNet article on quandles/quasoids. The latter predates all target papers, excluded. No new scholarly citation confirmed.

Slow archive/social follow-up:
- "Pokulevskii" "quandle" site:arxiv.org/abs after:2026-12-12
- "Pokulevskii" "biquandle" site:arxiv.org after:2026-12-15
- "quandle" "Pokulevskii" site:zenodo.org OR site:hal.science OR site:osf.io
- "hexagonmath.org" "Pokulevskii" site:mathoverflow.net OR site:math.stackexchange.com OR site:mathstodon.xyz

Returned own Hexagon and aiXiv pages, known AI Proof Watch, Donahue archive and the Li–Nasybullov–Yan problem card. No verified new citation to the target articles. Domain-filtered public searches do not amount to direct exhaustive database or social-network searches.

## Confirmed existing evidence from returned web text

- [AI Proof Watch](https://aiproofwatch.com/problems/quandle-orbit-series-extensions) again returned indexed chronology, exact author and title, the BibTeX key pokulevskii2026additive and URL https://hexagonmath.org/2612.01373v1, technical verification Unclear. Existing SEC-008, not a new independent citation.
- [aiXiv first paper](https://aixiv.online/abs/2612.04320) and [second paper](https://aixiv.online/abs/2612.05045) returned publication/indexing dates and Discuss (0) in indexed text; known [Q5.7](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-on-extension-closure-of-orbit-series-q) and [Q5.25](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25) links returned.
- [FIKM 10](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-10) and [FIKM 28](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-28) returned three and two partial result entries for aiXiv:2612.05790. Direct abstract inaccessible. All existing SEC-003.
- [Pell paper](https://hexagonmath.org/2612.02112v1) reference 21 is the first target paper; known self-citation excluded. First and second Hexagon records report no assigned DOI. The Donahue archive concerns earlier GitHub issues and mathematical constructions, not established new citation to these publications. Existing EXT-005.
- Known direct research-use citation by [Dugongue](https://github.com/Dugongue/MathProofs/blob/6273b5a54f9de518d21485f56debcad3a9251686/ManinGanzHexagonPaths/Topology.md#L9) retained from EXT-024 and PASS-062, not newly inspected this pass.

## GitHub commit-message searches

Global commit search, cap 25, committer-date descending:
- "2612.01373v1": zero returned.
- "2612.02112v1": zero returned.
- "2612.02511v1": zero returned.

These are indexed commit-message search results, not an exhaustive source-history or discussion scan. No new external commits confirmed.

## Outcome

No new verified external citation, indexing page or research-use group. Documented article research citation counts remain 1, 0, 0. No evidence record amended. Overall counts unchanged: 73 total; 14 research-use groups / 13 identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 8 secondary, 4 related, 1 technical. No Undermind used. Limits: two explicit direct access failures, incomplete public indexing, domain filters that return other domains, capped GitHub searches, no complete bibliography corpus scan or independent proof replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
