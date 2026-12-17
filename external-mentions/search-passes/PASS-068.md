# PASS-068 — separate AI Proof Watch result assessment and recent source history

Date: 2026-12-17 (local date). Type: Search.

## Scope and preparation

Read EXTERNAL_MENTIONS.md (classification and counts), MAINTENANCE.md, SEARCH_LOG.md tail, PASS-067, SEC-008 and EXT-024. Continued direct public internet backlink searches for all three Hexagon papers, without Undermind. Baseline 73 records, 14 research-use groups / 13 identifiers. Prioritized fresh results (two-day recency), title fragments, assessment-specific pages, and recent external repository source changes. Repeated some paper URLs deliberately for new indexing.

## Actual web search

Fast batch (2-day recency):
- "hexagonmath.org/2612.01373" -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com
- "hexagonmath.org/2612.02112" -site:hexagonmath.org -site:aixiv.online
- "hexagonmath.org/2612.02511" -site:hexagonmath.org -site:aixiv.online
- "Pokulevskii" "quandle" "cited" after:2026-12-16
- "Pokulevskii" "biquandle" "references" after:2026-12-16

Explicit empty-search response.

Slow batch:
- "Pokulevskii" "quandle" "December 17" -site:github.com
- "Pell-Number Filtrations" -site:hexagonmath.org -site:aixiv.online
- "Fenn, Ilyutko, Kauffman and Manturov" "Pokulevskii" -site:hexagonmath.org -site:aixiv.online
- "2612.01373" "normal closure" -site:hexagonmath.org -site:aixiv.online

Returned own Hexagon papers, aiXiv first and second abstracts, Q5.25, known AI Proof Watch problem page, and the newly discovered separate AI Proof Watch assessment page. Search exclusions do not always suppress matching known domains. Direct open and find for the new assessment URL both returned explicit tool access errors.

Slow follow-up:
- site:aiproofwatch.com/updates "Pokulevskii" "Pell"
- site:aiproofwatch.com/updates "Pokulevskii" "biquandle"
- site:aiproofwatch.com/updates "Pokulevskii" "quandle"

Returned assessment text, problem page, category index and own Pell paper. No distinct assessment of the Pell or biquandle papers established.

Final slow batch:
- "Pokulevskii" "quandle" "bibliography" -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com
- "Pokulevskii" "biquandle" -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com
- "Pokulevskii" "Pell" "quandle" -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com

Returned own paper/list pages, known aiXiv first and second abstracts and AI Proof Watch problem page. No full PDF analysis undertaken. No additional citing works established.

## New page — SEC-008

- **Separate result-assessment page (first observed 2026-12-17, PASS-068):** [Uniform stabilization of quandle orbits over a base with finitely many inner orbits](https://aiproofwatch.com/updates/additive-stabilization-bounds-for-quandle-orbit-series-and-group-tower-c17a176a), published in the 16 December update batch, independently of the problem/category page URLs within the same service. Two search responses returned its assessment text and bibliography. Reference [1] names Danil Pokulevskii and gives the exact Hexagon URL, citation key `pokulevskii2026additive`, and page-level pointers (pp. 4, 6, 12). The chronology labels the result a theorem dated 12 December; the assessment discusses uniform bounds under finiteness of the base's inner-orbit set or fibre isomorphism types and the group-tower comparison. The rating labels are AI-centered, Modest, Unclear (technical verification), Few (human understanding). The technical-verification text describes the author's reported AI reviews and lack of a completed human or formal check of the extension argument, rather than a new independent proof audit. No individual external reviewer identified. Direct open and find failed with explicit tool access errors; evidence comes from returned search-index text. This is a newly discovered third page within SEC-008, not a new independent author, mathematical-use group, or external proof verification.


The existing problem page, category index and new assessment all belong to AI Proof Watch. One additional externally indexed page, not another registry group. The result-specific assessment is distinct from the earlier problem-level listing. Publication date 16 December, first observed in this registry on 17 December.

## External repository source history

- Fetched main of Dugongue/MathProofs, revision 6273b5a54f9de518d21485f56debcad3a9251686 dated Dec 17 05:32:55 UTC. [Topology.md lines 9 and 42](https://github.com/Dugongue/MathProofs/blob/6273b5a54f9de518d21485f56debcad3a9251686/ManinGanzHexagonPaths/Topology.md#L9), unchanged blob b35daa8aa4b0873add927eba6cdf576627b52ef3, still directly cites and uses our first Hexagon paper. Existing EXT-024. Fetched the [latest commit](https://github.com/Dugongue/MathProofs/commit/6273b5a54f9de518d21485f56debcad3a9251686) and screened all 26 returned changed-file patch strings for Pokulevskii, 555tery, three Hexagon IDs and quandle (case insensitive). No matches. This is a patch-string screen, not proof-dependency audit of 26 papers.
- Fetched main of 0thernes/quandle-orbit-conduit-frontier: 4eb2a524aba87e943e79c3c9a5795c235d034c1f, Dec 15 15:12:04 UTC, unchanged. [paper/main.tex](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/paper/main.tex) blob f44ead970f344bd16ccbc9f35e171ee97ec50c7f and [paper/refs.bib](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/paper/refs.bib) blob eeb4504fae89c9283666b87797fe34a31840d675 have no matching surname, handle, or target Hexagon ID. Existing EXT-005 credit for earlier construction is not a citation to the published Pell paper.

## Outcome

New evidence page within existing SEC-008, no new independent research-use group, scientific citation, or catalogue service. Documented scholarly citation counts of the three target papers remain 1, 0, 0. Registry totals unchanged: 73 records, 14 research-use groups / 13 identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 8 secondary, 4 related, 1 technical. The previous cumulative inventory of nine visible external pages and one inaccessible identified aiXiv abstract grows to ten visible indexed pages plus that abstract. No claim that all pages are directly accessible. Limits: assessment direct open/find unavailable, incomplete search indexing, no exhaustive full-text corpus sweep or independent mathematical replay. Undermind not used.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
