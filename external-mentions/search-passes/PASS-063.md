# PASS-063 — direct web backlink search for three Hexagon papers

Date: 2026-12-17 (local date). Type: Search.

## Scope

User explicitly requested ordinary internet searches for links to the three Hexagon papers, without Undermind. Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and PASS-062 before classification and recording. Baseline 72 records / 14 primary research-use groups / 13 identifiers. Repeated exact URLs deliberately to verify earlier results using ordinary public web search; added unversioned link and PDF forms, social-domain filters and direct GitHub string searches. No Undermind used.

## Actual web queries

Slow, first batch (each with -site:hexagonmath.org):
- "hexagonmath.org/2612.01373v1"
- "hexagonmath.org/pdf/2612.01373v1"
- "hexagonmath.org/2612.02112v1"
- "hexagonmath.org/pdf/2612.02112v1"
- "hexagonmath.org/2612.02511v1"
- "hexagonmath.org/pdf/2612.02511v1"

Fast:
- "Additive Stabilization Bounds for Quandle Orbit Series and Group Towers" -site:hexagonmath.org -site:aixiv.online
- "Pell-Number Filtrations of Quandle Orbit Series" -site:hexagonmath.org -site:aixiv.online
- "Biquandles and switch algebras" "Pokulevskii" -site:hexagonmath.org -site:aixiv.online
- "hexagonmath.org" "Pokulevskii" -site:hexagonmath.org
- "2612.01373" "quandle" -site:hexagonmath.org
- "2612.02112" "quandle" -site:hexagonmath.org
- "2612.02511" "biquandle" -site:hexagonmath.org

Slow:
- "hexagonmath.org/2612.01373" OR "hexagonmath.org/2612.02112" OR "hexagonmath.org/2612.02511" site:x.com OR site:twitter.com OR site:bsky.app OR site:reddit.com
- "2612.01373" "Pokulevskii" -site:hexagonmath.org
- "2612.02112" "Pokulevskii" -site:hexagonmath.org
- "2612.02511" "Pokulevskii" -site:hexagonmath.org
- "2612.05790" "biquandle"
- "https://hexagonmath.org/2612.01373" -site:hexagonmath.org
- "https://hexagonmath.org/2612.02112" -site:hexagonmath.org
- "https://hexagonmath.org/2612.02511" -site:hexagonmath.org
- "hexagonmath.org" "2612.01373" site:github.com
- "hexagonmath.org" "2612.02112" site:github.com
- "hexagonmath.org" "2612.02511" site:github.com

Fast, follow-up:
- site:aixiv.online/problems "Pell-Number Filtrations" "5.25"
- site:aixiv.online "Biquandles and switch algebras" "hexagonmath.org"
- "hexagonmath.org/2612.02511" OR "hexagonmath.org/pdf/2612.02511" site:gitlab.com OR site:codeberg.org OR site:mathoverflow.net OR site:zenodo.org
- "hexagonmath.org/2612.01373" OR "hexagonmath.org/2612.02112" site:gitlab.com OR site:codeberg.org OR site:mathoverflow.net OR site:zenodo.org

Actual results include own Hexagon pages, already-known aiXiv records and unrelated arXiv/Is it solved? records sharing numerical IDs. Exclusion operators did not always exclude the named domains. No confirmed new external link from social-domain or other-platform searches. Codeberg blocked by robots. Direct open of https://aixiv.online/abs/2612.05790 returned an access error. No PDF full-text analysis undertaken; PDF snippets appearing in results concern our own paper or unrelated papers.

## GitHub exact string search

Six queries, cap 30, filtering own repository URLs from returned results:
- "hexagonmath.org/2612.01373": 12 returned, none external.
- "hexagonmath.org/2612.02112": 2, none external.
- "hexagonmath.org/2612.02511": 1, none external.
- "hexagonmath.org/pdf/2612.01373": 1, previously known Dugongue.
- "hexagonmath.org/pdf/2612.02112": 0.
- "hexagonmath.org/pdf/2612.02511": 0.

Known direct source [Dugongue Topology.md line 9](https://github.com/Dugongue/MathProofs/blob/6273b5a54f9de518d21485f56debcad3a9251686/ManinGanzHexagonPaths/Topology.md#L9), inspected directly in PASS-062, is returned again. Not a new citation. GitHub results are not a complete backlink index.

## Verified external page inventory

### Hexagon 2612.01373
- Dugongue above: direct PDF link and mathematical use, EXT-024.
- [aiXiv abstract](https://aixiv.online/abs/2612.04320): indexed text explicitly states source URL https://hexagonmath.org/2612.01373 and indexing date Dec 13.
- [BCNW Q5.7](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-on-extension-closure-of-orbit-series-q): indirect link via aiXiv identifier, SEC-003.

### Hexagon 2612.02112
- [aiXiv abstract](https://aixiv.online/abs/2612.05045): indexed text explicitly states source URL https://hexagonmath.org/2612.02112 and indexing date Dec 15.
- [BCNW Q5.25](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25): two result summaries link through aiXiv; no independent check recorded. SEC-003.

### Hexagon 2612.02511
- [FIKM Problem 10](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-10): three partial-result entries with aiXiv:2612.05790 and exact article title.
- [FIKM Problem 28](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-28): two partial-result entries for same article.
- [aiXiv:2612.05790](https://aixiv.online/abs/2612.05790): identifier corroborated by both problem pages but abstract page inaccessible in this pass. Do not count it as a directly inspected backlink. SEC-003.

Seven externally visible source pages in the evidence inventory (one direct scientific citation, two directly returned indexing records with Hexagon URLs, four problem pages with indirect article references); an eighth abstract record identified but inaccessible. No new groups or pages relative to PASS-062. Own Hexagon references and self-citations excluded. False matches include arXiv:2612.02112 (image edits), arXiv:2612.02511 (particle physics), and iis:2612.01373 (RH Lean roadmap prose check). Counts unchanged: 72 total, 14 research-use groups, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical. Ordinary public search cannot guarantee all incoming hyperlinks; unindexed/private pages and direct platform access limitations remain. No exhaustive corpus scan or proof replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
