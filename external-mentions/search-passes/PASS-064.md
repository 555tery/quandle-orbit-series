# PASS-064 — bibliographic-string search and direct problem-page confirmation

Date: 2026-12-17 (local date). Type: Search.

## Scope

Read EXTERNAL_MENTIONS.md (opening classification and counts), MAINTENANCE.md, SEARCH_LOG.md (tail), PASS-063 and SEC-003. User requested another pass continuing direct internet link searches for the three Hexagon papers, without Undermind. Baseline 72 records, 14 research-use groups / 13 identifiers. Used surname plus archive, exact bibliographic keys, alternative title fragments, direct catalogue page/API attempts and a version-pinned bibliography check. Some exact-title queries repeated deliberately to corroborate earlier findings with current returned source text. No Undermind.

## Actual web queries and access results

Slow batch:
- "Pokulevskii" "quandle" "Hexagon" -site:hexagonmath.org -site:aixiv.online
- "Pokulevskii" "2612.01373" OR "2612.02112" OR "2612.02511" -site:github.com
- "Additive Stabilization Bounds" "Pokulevskii" -site:hexagonmath.org
- "Pell-Number Filtrations" "Pokulevskii" -site:hexagonmath.org
- "Biquandles and switch algebras" "Pokulevskii" -site:hexagonmath.org

Fast batch:
- "2612.05790" site:aixiv.online
- "fenn-ilyutko-kauffman-manturov-problem-10" "2612.05790"
- "fenn-ilyutko-kauffman-manturov-problem-28" "2612.05790"
- "bonatto-crans-nasybullov-whitney-question-5-25" "2612.05045"
- "hexagon:2612.01373v1" OR "hexagon:2612.02112v1" OR "hexagon:2612.02511v1" -site:hexagonmath.org
- "Pokulevskii" "quandle" "references" site:hexagonmath.org after:2026-12-12

Slow follow-up:
- site:aixiv.online/problems "Pell-Number Filtrations" "5.25"
- site:hexagonmath.org "D. Pokulevskii" "quandle" -inurl:2612.01373 -inurl:2612.02112 -inurl:2612.02511
- site:hexagonmath.org "quandle" "orbit series" after:2026-12-12 -Pokulevskii
- site:hexagonmath.org "biquandle" after:2026-12-14 -Pokulevskii
- "Pokulevskii" "quandle" site:mathfell.com OR site:delphi.science OR site:openproofnetwork.org OR site:proofatlas.ai
- "Pokulevskii" "quandle" "2026" site:zenodo.org OR site:osf.io OR site:mathoverflow.net OR site:researchgate.net

Returned known Hexagon pages and search-list copies, aiXiv abstract and problem records, older unrelated biquandle literature and SciRate results. Search exclusion operators did not reliably suppress own pages. No new directly citing external work in the returned results. Own Pell paper reference 21 explicitly cites Additive Stabilization; self-citation excluded. No PDF full-text audit or full Hexagon archive scan; PDF search snippets alone are not new external citations.

## Stronger catalogue evidence

- **Direct page confirmation (PASS-064, 2026-12-17):** [BCNW Q5.25](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25) now returned its complete HTML text (39 lines; status at lines 21–25 and both result entries at lines 28–33). This directly corroborates the earlier search-index evidence in PASS-053: claimed disproof, no independent check, two entries for aiXiv:2612.05045. The API endpoint linked by the page remained inaccessible. The two FIKM problem pages again returned their indexed text, but direct opens and the third paper abstract remained inaccessible. Both earlier abstract records retain Discuss (0) in the returned search text. No new citation, problem linkage, or external review; this is stronger access-level evidence for the existing record.


The [geometric-topology problem index](https://aixiv.online/problems?area=math.GT) returned both Problem 10 and Problem 28 with one paper each. This independently corroborates the existing link structure within the same indexing service, not an independent scholarly source. [Problem 10](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-10) and [Problem 28](https://aixiv.online/problems/fenn-ilyutko-kauffman-manturov-problem-28) returned their indexed descriptions of three and two partial results respectively. Direct opening each returned access errors. Direct open of https://aixiv.online/abs/2612.05790 likewise failed. The [first abstract](https://aixiv.online/abs/2612.04320) and [second abstract](https://aixiv.online/abs/2612.05045) returned indexed source URLs and Discuss (0). The [Q5.7 page](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-on-extension-closure-of-orbit-series-q) also returned its known indexed result.

## Exact GitHub bibliography search

Queries (cap 25, filter own repository URLs from results):
- "hexagon:2612.01373v1": 2 own results, no external.
- "hexagon:2612.02112v1": 0.
- "hexagon:2612.02511v1": 2 own results, no external.
- "Pell-Number Filtrations" "quandle" -user:555tery: 0.

Fetched current main of 0thernes/quandle-orbit-conduit-frontier: 4eb2a524aba87e943e79c3c9a5795c235d034c1f, 2026-12-15 15:12:04 UTC, unchanged from prior manuscript-level checks. Read [paper/main.tex](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/paper/main.tex) (blob f44ead970f344bd16ccbc9f35e171ee97ec50c7f) and [paper/refs.bib](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/paper/refs.bib) (blob eeb4504fae89c9283666b87797fe34a31840d675), no match for author surname, handle or any of the three Hexagon IDs. Existing EXT-005 README attribution to earlier GitHub construction is not a citation to the published Pell paper. No claim about every external version.

## Outcome

No new direct citation or new source page relative to PASS-063. Existing direct research-use citation of Additive Stabilization by Dugongue remains EXT-024 (not a new finding in this pass). Article-level observed counts remain 1, 0, 0. SEC-003 supplemented with direct HTML confirmation of Q5.25. Root counts unchanged: 72 records, 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical. Access restrictions on aiXiv third abstract, FIKM direct pages and Q5.25 API; incomplete indexing and no full-text sweep or independent mathematical replay. Counts are confirmed minima, not complete backlink totals.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
