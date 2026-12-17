# PASS-069 — MathWorld citation, Delphi impact-page mention and fresh source history

Date: 2026-12-18 (local date, UTC+7). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md tail, PASS-049, PASS-068, PASS-067, PASS-066, PASS-062, PASS-056, PASS-054 (some returned text truncated), EXT-009, EXT-026, SEC-003, SEC-005 and SEC-008. Actual main had progressed through PASS-068, so prior PASS-049 conversation snapshot is obsolete. Baseline 73 records, 14 research-use groups / 13 external identifiers, 8 secondary records. Focused on fresh external references, reference works and changed external research sources; repeated recent surname query to detect fresh indexing.

## Web searches actually submitted

- Slow, three-day window: "555tery" "Collatz" December 18 2026; "Pokulevskii" "quandle" after:2026-12-17.
- Slow: "John-Colvin" "Collatz" "defect" -site:github.com; "quandle-orbit-series" "Collatz" -site:github.com -site:github.io.
- Slow: "Pokulevskii" site:mathworld.wolfram.com; "Pokulevskii" "Quandle" "Weisstein".
- Fast: site:mathworld.wolfram.com/Quandle.html "Pokulevskii"; "Pokulevskii" "Additive Stabilization Bounds" MathWorld. Also submitted "Pokulevskii" site:mathworld.wolfram.com "Pell" OR "biquandle".
- Slow: "Pokulevskii" "sharp bounds" quandle -site:mathworld.wolfram.com -site:hexagonmath.org -site:aixiv.online; "Pokulevskii" "MathWorld" quandle -site:mathworld.wolfram.com; "555tery" "quandle" site:mathworld.wolfram.com.
- Slow: site:sirui-lu.com/projects/delphi/impact/ "555tery" "SEC-005".

Returned the two new external pages described below, own publications, existing AI Proof Watch assessment, aiXiv first abstract, known Optimization Problems 4c and Cairn records, old MaRDI quandle literature and Gitwal self-post. The earlier Li–Nasybullov–Yan article mirror is not a new citation. Domain filters did not consistently exclude all known domains. No additional scholarly citation or verified Colvin dependency in these returned web results.

## New evidence record SEC-009 — MathWorld

[Quandle](https://mathworld.wolfram.com/Quandle.html), Further Details and References, surfaced through surname/recency search. Both search engines returned mathematical exposition explicitly crediting Pokulevskii (2026) with the sharp depth estimate and the extension-closure consequence, plus the complete four-entry bibliography, including the exact Hexagon 2612.01373v1 citation. The other references are Joyce, Matveev, and Bonatto–Crans–Nasybullov–Whitney. Two direct opening attempts returned access errors. Exact publication date and individual editorial author unverified; search metadata reported "yesterday". The reference-work citation is substantively more than title indexing, but does not establish a new mathematical derivation or independent proof check. Add SEC-009 under secondary dissemination. No increase to research-use or scholarly citation counts.

## Existing SEC-005 — Delphi project impact page

[Sirui Lu's Delphi.science impact page](https://sirui-lu.com/projects/delphi/impact/), section Ecosystem, dated December 2026, explicitly names 555tery/quandle-orbit-series and its SEC-005 bibliographic-index record. Returned in two separate slow searches, including exact SEC-005 query. Direct open and find both returned access errors. This is external acknowledgment of our registry's use of Delphi, not a citation or use of a mathematical theorem. Add supplemental context to SEC-005, not another secondary group. No individual authorship or exact date beyond the displayed site name and month independently verified. The site's aggregate downstream-impact counts are not counts of citations to our research.

## Fresh source history

- John-Colvin/By-The-Numbers main 8c349e616843f74b870e47aae99f85515c0e5155 (16 Dec 17:09:47 UTC), release 40, unchanged relative to PASS-054; 1337isnot1337/collatz main ff8d53c5a32c3da1884fd35c897c95b396bd34a0 (11 Dec 04:11:23 UTC), unchanged. No further current-main changes shown; not a complete branch or comment census.
- Dugongue/MathProofs main advanced to [154bc306](https://github.com/Dugongue/MathProofs/commit/154bc30645f37ab3b78e39b765bd46f593c53fae) (17 Dec 21:59:02 UTC). Latest commit returned six changed-file patches for ExactQueryComplexityII and README; screened all six for our surname, handle, three Hexagon IDs and quandle, with no matching lines. Not a complete intervening history audit. [Topology.md at current revision](https://github.com/Dugongue/MathProofs/blob/154bc30645f37ab3b78e39b765bd46f593c53fae/ManinGanzHexagonPaths/Topology.md#L9), unchanged blob b35daa8aa4b0873add927eba6cdf576627b52ef3, retains explicit use of Proposition 3.2 and Theorem 4.2, already EXT-024. No new research dependency established.

## Outcome

One new reference-work citation (SEC-009) and one supplemental external acknowledgment (SEC-005). Total 74 evidence records, 14 research-use groups / 13 external identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. Documented research citations to the three Hexagon papers remain 1, 0, 0; MathWorld and AI Proof Watch are distinguished as secondary sources with named references. No independent mathematical or computational replay; no Undermind used. Limits: direct MathWorld and Sirui Lu page retrieval failed, incomplete web indexing and selected latest-commit scope. No claim of exhaustive coverage or proof correctness.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
