# PASS-062 — Hexagon-paper-specific citation audit and third aiXiv indexing

Date: 2026-12-17 (local date). Type: Search.

## Preparation and scope

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-061, relevant excerpts of PASS-057, EXT-024, SEC-003 and EXT-005. Baseline 72 records, 14 documented research-use groups / 13 external identifiers. User requested citations specifically to the published Hexagon papers, not broad citations of earlier GitHub results. Repeated selected exact title queries to refresh the paper-specific evidence and discover the third aiXiv record; added archive-qualified URLs, PDF link strings, and author-profile navigation.

## Publication inventory

Opened [Hexagon author profile](https://hexagonmath.org/users/user_3f231997-f1c3-41ce-a2f9-2f3f9fab77bf), which lists exactly three submitted works at the observed snapshot, with publication dates and page counts:
- [Additive Stabilization Bounds for Quandle Orbit Series and Group Towers](https://hexagonmath.org/2612.01373v1), Dec 12, 13 pages.
- [Pell-Number Filtrations of Quandle Orbit Series and Unbounded Reductivity Indices](https://hexagonmath.org/2612.02112v1), Dec 14, 18 pages.
- [Biquandles and switch algebras: Progress on Problems 10 and 28 of Fenn, Ilyutko, Kauffman and Manturov](https://hexagonmath.org/2612.02511v1), Dec 15, 35 pages.

First and second paper metadata explicitly report no assigned DOI. Third paper direct open initially failed; following its link from the author profile returned its landing page with abstract, provenance and 45 outgoing references. The first paper page lists 13 outgoing references, the second 22, including reference 21 to our first paper (self-citation, already PASS-057). These are outgoing references, not incoming citation counts. No full PDF proof audit in this pass.

Followed the [Hexagon API root](https://hexagonmath.org/api/v1), which returned JSON identifying read-only work and source-tree endpoints. Attempts to open /api/v1/openapi.json, /api/v1/works, /api/v1/works/2612.02511v1 and /search?q=quandle failed. No comprehensive server-side reverse-reference enumeration was possible. PASS-061 already found no resolved seeds in Undermind, so did not repeat that unchanged query.

## Actual public web queries

Slow search strings submitted:
- "Danil Pokulevskii" site:hexagonmath.org
- "Additive Stabilization Bounds for Quandle Orbit Series and Group Towers" -site:hexagonmath.org
- "Pell-Number Filtrations of Quandle Orbit Series" -site:hexagonmath.org
- "Pokulevskii" site:hexagonmath.org "references"
- "Pokulevskii" "Biquandles and switch algebras" -site:hexagonmath.org
- "hexagonmath.org/2612.01373" -site:hexagonmath.org
- "hexagonmath.org/2612.02112" -site:hexagonmath.org
- "hexagonmath.org/2612.02511" -site:hexagonmath.org
- site:hexagonmath.org/pdf "Pokulevskii" -2612.01373 -2612.02112 -2612.02511
- "Pokulevskii" "hexagon" -site:hexagonmath.org -site:aixiv.online
- "hexagon:2612.01373v1" OR "hexagon:2612.02112v1" OR "hexagon:2612.02511v1"
- site:aixiv.online "Biquandles and switch algebras"
- site:hexagonmath.org "quandle" "Pokulevskii" -site:hexagonmath.org/users
- "Pokulevskii" "free biquandle" "residual finiteness"
- "Pokulevskii" "normal closure" "undecidable"
- "2612.05790" "biquandle" -site:aixiv.online
- "Biquandles and switch algebras" "Pokulevskii"
- site:aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-10 "2612.05790"
- site:aixiv.online/abs/2612.05790

Returned own Hexagon metadata/PDF snippets, known aiXiv records and new problem linkage described below, unrelated SciRate results, and archive collision arXiv:2612.05790 (ARUS ultrasound simulator, identified by SciXplorer and arXiv mirror). Do not confuse the latter with aiXiv:2612.05790. Search result sets contain own-page matches even in some exclusion queries; no exhaustive coverage asserted. No new directly citing external paper established from web results.

## New documentary evidence: SEC-003

- **Third Hexagon paper indexed, first observed 2026-12-17 (PASS-062):** The Hexagon author profile lists [Biquandles and switch algebras: Progress on Problems 10 and 28 of Fenn, Ilyutko, Kauffman and Manturov](https://hexagonmath.org/2612.02511v1), published 15 December, 35 pages. aiXiv identifies the work as [aiXiv:2612.05790](https://aixiv.online/abs/2612.05790) in its indexed [Problem 10](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-10) and [Problem 28](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-28) records. The former lists three partial-result entries (weak/strong biquandles, switch algebra, and a combined split-link/partial-object/path-model summary); the latter lists two (free biquandle and residual finiteness; split-link/partial-object/path-model summary). Both mark the problems as not resolved, with partial progress dated 15 December; the geometric-topology problem index lists one paper for Problem 10. The actual indexing date of the third paper is not established. Both problem texts were retrieved from the search index, but direct opens of the problem pages and the abstract record failed. These are index-generated summaries of the same paper, with overlap between the problem records, not five independent results, reviews or citations. No independent verification or downstream use established. Extend SEC-003 without adding an independent evidence group.


The earlier aiXiv:2612.04320 and aiXiv:2612.05045 returned their known abstracts and Discuss (0) in search snippets. Third abstract direct access failed, so its comment/reproduction count is unknown. The problem pages are not independent confirmation of correctness.

## GitHub exact paper citations

Code search cap 25:
- "hexagonmath.org" "Pokulevskii" -user:555tery: four returned (Dugongue Topology.md and three Donahue frontier report files).
- "hexagonmath.org/pdf/2612.01373v1" -user:555tery: one returned (known Dugongue).
- "hexagonmath.org/2612.02112v1" -user:555tery: none.
- "hexagonmath.org/2612.02511v1" -user:555tery: none.
- "Biquandles and switch algebras" -user:555tery: none.
- "residual finiteness" "free skew" "permutation table" -user:555tery: none.

Directly verified [Dugongue Topology.md lines 9 and 42](https://github.com/Dugongue/MathProofs/blob/6273b5a54f9de518d21485f56debcad3a9251686/ManinGanzHexagonPaths/Topology.md#L9), blob b35daa8aa4b0873add927eba6cdf576627b52ef3. Explicit link to Hexagon PDF, Proposition 3.2 and Theorem 4.2, with mathematical use of normal-closure towers and repeated differences in undecidability research. Existing EXT-024, no new group.

Directly inspected [Donahue Report.md](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/19acd33b83ca0e90be01252871be5ddf0f428bf2/Report.md), blob 6e4e24fe0f346610370389beb62b96630ad2fc03, and [comparisons.json](https://github.com/0thernes/erdos-142-state-of-the-frontier/blob/19acd33b83ca0e90be01252871be5ddf0f428bf2/data/comparisons.json), blob 74efa30e003ce20e78da6e4ea30890fdf6ffe5da. They cite our GitHub Behrend witness, Palomar and external-mentions registry, but the Hexagon reference at Report.md line 1442 is to Igor Silva's 2612.00512v1, not any of the three target papers. The HTML report result was not separately inspected. Do not count the co-occurrence of surname and archive domain as an article citation. Existing Donahue BCNW Q5.25 attribution refers to our earlier construction; EXT-005 records that its pinned TeX and bibliography did not contain the article attribution, not a confirmed citation of the Pell paper.

## Outcome and article-specific counts

In the checked evidence, one direct external citation/use of the Dec 12 Additive Stabilization paper (Dugongue), no located direct external citation of the Dec 14 Pell paper or Dec 15 biquandle paper. All three now represented in aiXiv's search-index evidence. One self-citation of the first paper by the second, excluded. These counts are documented minima, not platform-wide citation totals. No new independent citation or mathematical-use group. Supplemented SEC-003 with the third paper and two problem linkages. Root statistics unchanged: 14 primary groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limits: direct Hexagon API endpoints and aiXiv third-paper/problem opens inaccessible, incomplete search and code indexing, no citation graph seed keys from previous pass, no full archive scan or independent proof replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
