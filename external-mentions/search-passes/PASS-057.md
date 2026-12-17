# PASS-057 — inherited abc exposition, second-order quandle references and catalogue identifiers

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Confirmed PASS-056 already present in main, read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and PASS-056, relevant excerpts of PASS-055, PASS-042 and PASS-043. Read EXT-002, EXT-005, EXT-006, EXT-015, EXT-037 and REL-002. Baseline 72 records, 14 research-use groups / 13 external identifiers. Shifted to exact links of known external users, second-order citation specificity, newly pushed repositories and provenance of copied acknowledgments. Repeated selected broad searches only for fresh indexing and direct catalogue verification.

## Public literature and mathematical sites

Fast queries actually submitted:
- "Pokulevskii" "quandle" "references" -site:github.com -site:hexagonmath.org -site:aixiv.online (7 days)
- "555tery" "quandle" site:gitlab.com OR site:codeberg.org OR site:mathoverflow.net (30 days)
- "Pokulevskii" "Behrend" -site:github.com -site:teorth.github.io -site:delphi.science (7 days)
- "Pell-Number Filtrations" -site:github.com -site:hexagonmath.org -site:aixiv.online
- "quandle-orbit-series" "Jespers" -site:github.com
- "555tery" "Palomar" site:zenodo.org OR site:doi.org OR site:osf.io

Slow queries actually submitted:
- "quandle" "Pokulevskii" "Jespers"
- "555tery" "C-58" -site:github.com -site:cairn-commons.com
- "Danil Pokulevskii" "quandle" site:zenodo.org OR site:hal.science OR site:arxiv.org OR site:openalex.org
- "555tery" site:mathoverflow.net OR site:oeis.org OR site:erdosproblems.com

Returned own Hexagon papers and catalogue listings, earlier quandle literature on ResearchGate, unrelated Pell-number papers and AI Proof Watch number-theory tracker pages. The [Barritz 65-cell weighted torus construction](https://hexagonmath.org/2612.01403v1) reappeared in a Hexagon listing; already examined PASS-042, not a new source dependency. [Optimization Problems 4c](https://teorth.github.io/optimizationproblems/constants/4c.html) retains the historical 73/250 result and Palomar verification; already EXT-003. The Donahue archive search result retains known references. [Gitwal Nov 27 mirror](https://gitwal.com/mentions?before=2026-11-27T16%3A42%3A28.000Z) displays an announcement of our Behrend improvement by @EKapov, not an independently authored citation. Codeberg and erdosproblems.com returned robots restrictions. Domain-filter searches are incomplete, not direct searches of every database.

Directly opened [Hexagon 2612.01373v1](https://hexagonmath.org/2612.01373v1) and [2612.02112v1](https://hexagonmath.org/2612.02112v1) and located their identifiers and references sections. Both explicitly state DOI not assigned, and the second paper cites the first at reference 21; this is a self-citation. The second paper also cites Donahue's 0TH-2026-032 at reference 5, an outgoing reference, not a new citation to our work. The lack of DOI is a practical limitation for DOI-based citation lookup, not evidence that no citations exist. No new external attribution confirmed in web results.

## Exact links and second-order quandle chain

GitHub code search (cap 20), actual queries and returned counts:
- "ogawa-tdu" "Behrend" -user:555tery: 0.
- "alchemist2014" "Riesz" -user:555tery: 0.
- "Dugongue" "Topology.md" -user:555tery -user:Dugongue: 0.
- "quandle-orbit-conduit-frontier" -user:555tery -user:0thernes: 3 (Toolbloxindex PROOF.md, metadata.json and manuscript).
- "555tery/quandle-orbit-series/issues/14" -user:555tery: 1 (known Donahue README).
- "555tery/quandle-orbit-series/issues/5" -user:555tery: 0.

Inspected [Correia's proof overview](https://github.com/Toolbloxindex/solved-problems/blob/df0a6227cefb33c4807ce70ccdd5406a73189686/research/nasybullov-quandle-orbit-series-tree/PROOF.md#L15) (blob df10fcd6290cf8de7c87525244eb0eb3315d3143) and [TeX manuscript](https://github.com/Toolbloxindex/solved-problems/blob/df0a6227cefb33c4807ce70ccdd5406a73189686/research/nasybullov-quandle-orbit-series-tree/paper/nasybullov-quandle-orbit-series-tree.tex#L75-L82) (blob 75df4ac913664ef4394f101bc251c83e4795cd8a), which credits Donahue's order-six pair and census, not our BCNW construction. Acknowledgments lines 234–236 likewise name Donahue. The claimed classification through order 15 and the cyclic family with m dividing r and s are distinct results. Directly checked [Donahue README line 22](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/README.md#L22), which credits our UT_d transvection construction for BCNW Q5.25 Part 2, and [Donahue paper main.tex lines 221–223](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/paper/main.tex#L221-L223) (blob f44ead970f344bd16ccbc9f35e171ee97ec50c7f), which gives the separate six-element pair via permutations on the four-element orbit. Also fetched UTTransvection.lean at the same revision. The source distinguishes C1 (unbounded reductivity) from C4 (tree twins). This confirms why the known Correia-to-Donahue citation does not establish transitive use of our specific result. Already screened REL-002, EXT-005 and PASS-050; no new entry or change of status. No independent proof replay.

## Repository history and inherited exposition

GitHub repository searches (cap 25):
- "555tery" in:readme pushed:>=2026-12-16: 17 returned repositories (own, Donahue, Davis and copies, lnv-louis, GigaLean corpus).
- "quandle-orbit-series" in:readme pushed:>=2026-12-16: 2 (own and Donahue archive).
- "Pokulevskii" in:readme pushed:>=2026-12-16: 3 (own, Donahue atlas and dossier).
No claim of exhaustive coverage.

Fetched main heads of nine abc reading-edition repositories:
- 1337isnot1337/alpoge-lean-deobfuscated: 54edabc31e96d4ed6d71259e9faca41a4c075704, Dec 17 05:41:26 UTC.
- andreasholmstrom/alpoge-lean-deobfuscated-abc-20261216: 4ae1fb1bd74a9d2051bbf787beef58f9a4a78d91, Dec 16 09:02:15 UTC.
- orda-aska/alpoge-lean-deobfuscated: 63f6e37eb8a93944bd9c5754bee56bef67c1e564.
- rephug/alpoge-lean-deobfuscated: efc00e91ecbccae91bbf7e8846550be8ef5cea99.
- rune-gh/alpoge-lean-deobfuscated: dd95ebee78e793203e27656b37ef94c1a0160e2e.
- EpsilonPhoenix/alpoge-lean-deobfuscated: 194be2ff4982236210fbf1640be87a608ff17e62.
- innov8ion/alpoge-lean-deobfuscated: 42c14b6b850563f3ebbe22978c8aaa9965999cd9.
- aksbhaskar/alpoge-lean-deobfuscated: b4d9c650537586a1dabe06c4b52359a16a5a29c2.
- abu-aska/alpoge-lean-deobfuscated: b32879737732fb2c8dbbb9ea1b7eb2bbf249028b.

All eight additional returned heads have Davis-edition merge messages, dated Dec 16. Selected four repositories for actual pinned README and RATIONAL_ABC.md reads (eight files), rather than counting repository names as citations. The other five candidate copies were not fully audited.

- **Repository-wide acknowledgment and inherited copies (PASS-057, observed 2026-12-17):** [Davis's current README, line 93](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/54edabc31e96d4ed6d71259e9faca41a4c075704/README.md#L93) explicitly thanks 555tery among contributors of pull requests. The current [RATIONAL_ABC.md, lines 210–212](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/blob/54edabc31e96d4ed6d71259e9faca41a4c075704/RATIONAL_ABC.md#L210-L212) retains the specific two-comment attribution. The same file blob 72fdc2dff8c6253df9e764de0ec8e315706901be is present in [innov8ion](https://github.com/innov8ion/alpoge-lean-deobfuscated/blob/42c14b6b850563f3ebbe22978c8aaa9965999cd9/RATIONAL_ABC.md#L210-L212) and [orda-aska](https://github.com/orda-aska/alpoge-lean-deobfuscated/blob/63f6e37eb8a93944bd9c5754bee56bef67c1e564/RATIONAL_ABC.md#L210-L212). [andreasholmstrom's Dec 16 snapshot](https://github.com/andreasholmstrom/alpoge-lean-deobfuscated-abc-20261216/blob/4ae1fb1bd74a9d2051bbf787beef58f9a4a78d91/RATIONAL_ABC.md#L165-L167) retains identical credit sentences in an earlier file blob ede10f7a3b7d2695453f3e4b5863884e97f94718. All four fetched README files have identical blob a2f7e9ced8d6b2d9359b8c72c517f563a197fe7d. These are inherited acknowledgments in common-history copies, not new independent attributions, nor evidence of mathematical theorems depending on our original work. No separate evidence group. Initial date of the root README thanks was not determined; current revision dates are not dates of first acknowledgment.


The original proof is the Alpöge–Anonymous–Claude corpus; these credits concern our exposition and PR contribution, not original authorship of the theorem. Supplement EXT-037 only.

## Outcome

No new independent mathematical-use group, citation group or reclassification. One existing evidence record EXT-037 supplemented with the root acknowledgment and verified inherited source text. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limits: Codeberg and Erdős Problems robots restrictions, DOI not assigned to the two checked Hexagon papers, capped and incomplete indexes, no complete history of every copy, no independent mathematical or Lean replay. No assertion of exhaustive coverage or absence of all new references.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
