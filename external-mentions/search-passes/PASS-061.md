# PASS-061 — scholarly citation-graph eligibility and exact quandle source checks

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and excerpts of PASS-060 and PASS-057, EXT-005, EXT-024 and REL-003. Baseline 72 records, 14 research-use groups / 13 external identifiers. New focus: eligibility for a direct scholarly citation-graph search in Undermind, collision of unqualified preprint identifiers between archives, and fresh checks of the specific external quandle work rather than treating all subsequent work of an author as a dependency.

## Scholarly corpus lookup (Undermind)

Used the existing Quandle orbit series novelty audit October 2026 workspace. Read orientation and listed workspaces before lookup. Queried exact bibliographic metadata for the following three preprints in a single lookup:
- Danil Pokulevskii (2026), Additive Stabilization Bounds for Quandle Orbit Series and Group Towers, Hexagon 2612.01373v1.
- Danil Pokulevskii (2026), Pell-Number Filtrations of Quandle Orbit Series and Unbounded Reductivity Indices, Hexagon 2612.02112v1.
- Danil Pokulevskii (2026), Biquandles and switch algebras, Hexagon 2612.02511v1.

Returned "No references resolved." Author lookup using Danil Pokulevskii, Pokulevsky, Pokulevskiy, ORCID 0009-0005-9873-1294, quandle orbit series, reductivity, Pell-number filtrations and biquandles returned no matching author candidates in the searched corpus. No eligible cite keys for a reliable incoming-citation traversal; did not substitute unrelated arXiv papers with identical numbers or launch an asynchronous search. This is a coverage limitation, not evidence that the actual publications or citations do not exist. No workspace or folder created.

## Public web and identifier provenance

Fast queries actually submitted:
- "Pokulevskii" "quandle" "normal closure" -site:github.com -site:hexagonmath.org -site:aixiv.online (30 days)
- "quandle" "orbit series" "undecidable" stabilization (30 days)
- "555tery" "transvection" quandle -site:github.com (30 days)
- "quandle" "Pell" "reductivity" -site:github.com (30 days)
- "Pokulevskii" "biquandle" site:mathoverflow.net OR site:zenodo.org OR site:hal.science
- "quandle-orbit-series" site:gitlab.com OR site:codeberg.org OR site:gitlab.io

Slow queries actually submitted:
- "Pokulevskii" "quandle" "Dugongue"
- "Undecidable stabilization in conjugation quandles"
- "Danil Pokulevskii" "biquandles" December 2026 (7 days)
- "555tery" "quandle" site:mathfell.com OR site:openproofnetwork.org OR site:lefttosolve.com

Returned own Hexagon papers and listings, previously indexed [aiXiv Q5.25](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25) and [aiXiv Pell paper](https://aixiv.online/abs/2612.05045) with no independent check recorded on the indexed problem page, older Belk–McGrail undecidability literature, conference abstract search snippets on biquandles, unrelated knot-theory publications and subject listings. No conference PDF inspected in this pass; abstract snippets do not establish attribution or absence of a citation. Codeberg blocked by robots. Returned Hexagon Pell metadata confirms no assigned DOI at the observed version. [Hexagon December list page 11](https://hexagonmath.org/list/2612?page=11) identifies our Fenn–Ilyutko–Kauffman–Manturov preprint; this is own-publication metadata.

Opened [arXiv 2612.01373](https://arxiv.org/abs/2612.01373) directly: Dario Rossi et al., Moiré Replica Bands in WSe2/WS2, submitted 1 December, unrelated to our Hexagon 2612.01373v1. Direct open of arXiv 2612.02112 failed; the distinct title and archive were confirmed from the pinned daily index below. These are identifier collisions, not citations to our work.

## Exact GitHub searches and source verification

Code search cap 20:
- "2612.01373" -user:555tery: 16 returned, including one previously known Dugongue reference; remaining paths contain arXiv aggregators, a different isitsolved journal identifier or numeric data. Not all contents audited.
- "2612.02112" -user:555tery: 12 returned, predominantly daily arXiv trackers and numeric data.
- "Undecidable stabilization" "quandle" -user:Dugongue: three returned, all our own registry records.
- "7133275995" "quandle" -user:555tery: one returned, known Donahue README, EXT-005.
- "orbit series" "Pell" -user:555tery: 20 returned (capped); paths include unrelated Pisot-number research, other algebraic and orbit-related research, and data. Selected first mathematical match for direct inspection; not all hits individually audited.

Primary source checks:
- [Dugongue Topology.md](https://github.com/Dugongue/MathProofs/blob/6273b5a54f9de518d21485f56debcad3a9251686/ManinGanzHexagonPaths/Topology.md#L9), blob b35daa8aa4b0873add927eba6cdf576627b52ef3, is unchanged from PASS-051. Explicitly credits Proposition 3.2 and Theorem 4.2 of our stabilization preprint, uses normal-closure towers and repeated differences, rederives comparison before dividing out the center (line 42). Already documented primary use EXT-024; no new result in this file and no additional downstream source found by the exact title query.
- [FlareZ123 class-two completion](https://github.com/FlareZ123/sniper/blob/main/problems/quandle-orbit-series-recognition/im-results/class-two-completion-agent8.md), blob b632ca7f836c5544c2ebd485a17b0f54d1555dab, and [stabilizer flags](https://github.com/FlareZ123/sniper/blob/main/problems/quandle-orbit-series-recognition/im-results/stabilizer-flag-transfer-agent8.md), blob d2e0d0537731aa133431ac62697c71952f9d2023, both author-dated Dec 4, address Li–Nasybullov–Yan arXiv:2612.03141v1. The first claims completion of class-two recognition cases by weighted graph realization; the second develops index-p stabilizer flags on marked group coset spaces. Neither returned text contains matching named attribution. No priority determination, no proof replay, no reclassification of REL-003. The branch URLs are mutable; record observed blobs.
- [Ralf Stephan BB61 README](https://github.com/rwst/lean-code/blob/a58c1a4348607997c806bb619a392954c693a358/BB61/README.md#L3459), blob 5cd21650f9b4dfed0164f517b58d64546fb7cf43, uses Pell numbers in Pisot-number non-uniform-distribution research, not quandle filtration. No matching author or repo attribution in returned text.
- [Jinhong Park weekly arXiv picks](https://github.com/jinhong-park/jinhong-park.github.io/blob/b0005e4ac1767178c0b6800e86d1655c30af532d/_posts/2026-11-30-Nov5weeks.markdown#L661), blob 25a9128c3fe9364ec7b8cbd6545efb46cc9d675d, links arXiv:2612.01373 to the moiré-band paper, not our Hexagon work.
- [bareblackfoot Korean arXiv digest](https://github.com/bareblackfoot/paper_summary/blob/d73371cabe3cd46ad6ae2bf47e03ddbfa906d25e/database/daily/2026-12-02.md#L1098), blob 13739ab4952052bd75f00fa4b4588327c9e393ed, identifies arXiv:2612.02112 as Local Background Fitting for Reference-Based Localization of Generative Image Edits. Distinct from our Pell paper. Do not count translated or syndicated arXiv digests as citations to Hexagon.

## Public mathematical discussions

Fetched PR review/comment timelines at lefttosolve2/open-math-agents for 101987 (5 returned), 89769 (5), 89784 (5), 101836 (6). Filtered to non-555tery reviews/comments dated Dec 17 onward.
- [Darné PR 101987 review by jswiergo, 17 December 00:52:17 UTC](https://github.com/lefttosolve2/open-math-agents/pull/101987#pullrequestreview-6383152706) approves fidelity of the residual nilpotence question and left-translation convention, referencing Darné arXiv:2205.02480v3 p.16 and follow-up. It does not discuss or check our infinite-dihedral counterexample. No new external review of our proof; EXT-030 remains the relevant earlier evidence.
- Skew braces PR 89784 returned the same jswiergo statement-fidelity review already excluded in PASS-058; the other two timelines yielded no matching Dec 17 non-author events. No claims regarding all unreturned discussion pages.

## Outcome

No new confirmed independent research-use group, citation, or review of our mathematical results. No evidence record amended. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. New practical finding: exact Hexagon metadata and author lookup do not resolve in the tested Undermind corpus; unqualified numeric identifiers produce demonstrable cross-archive false positives. Future citation traversal should use verified archive-qualified identifiers and titles rather than bare numbers. Limits: Codeberg robots, incomplete search indexing and capped results, one inaccessible arXiv page, no citation seed keys, no recursive proof audit or independent replay. No exhaustive coverage claim.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
