# PASS-044 — orbit-series tree descendants, bibliographic reconciliation and fresh mentions

Date: 2026-12-16. Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-043, REL-002, REL-003 and EXT-005. Baseline: 72 evidence records, 14 primary research-use groups / 13 external identifiers. Targeted downstream orbit-series tree recognition, bibliography adoption after prior-work corrections, and fresh external activity. No independent mathematical replay.

## Public web

Queries submitted:
- "orbit series" "quandle" "Pokulevskii"
- "orbit series" "quandle" "stabilization" December 2026
- "Pell-Number Filtrations" quandle
- "Pokulevskii" "biquandles" "switch"
- "quandle-orbit-series" -site:github.com -site:github.io
- "555tery" site:palomar-registry.org
- "555tery" site:cairn-commons.com
- "555tery" site:hexagonmath.org
- "quandle orbit" "stabilization" "Dugongue"
- "Additive Stabilization Bounds" -site:hexagonmath.org -site:aixiv.online
- "Pell-Number Filtrations" -site:hexagonmath.org -site:aixiv.online
- "555tery" "PALOMAR-2026-12-13-000020"
- "Pokulevskii" site:aiprovedwhat.com
- "555tery" site:aiprovedwhat.com
- "555tery" site:lefttosolve.com -site:github.com
- "Pokulevskii" "quandle" site:scirate.com OR site:arxiv-troller.com OR site:peerrevenue.com

Known direct sources reconfirmed: [Hexagon additive stabilization](https://hexagonmath.org/2612.01373v1), [aiXiv additive stabilization](https://aixiv.online/abs/2612.04320), [aiXiv Pell filtrations](https://aixiv.online/abs/2612.05045), [BCNW Q5.7 problem page](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-on-extension-closure-of-orbit-series-q), [Cairn C-58](https://cairn-commons.com/claims/C-58), [Optimization Problems 4c](https://teorth.github.io/optimizationproblems/constants/4c.html). The last explicitly retains mechanical verification PALOMAR-2026-12-13-000020 v1. Other search hits concern the original Li–Nasybullov–Yan paper or unrelated stabilization work. No new confirmed citation from these indexed results. The four last queries returned no results in the web search tool. Direct opens of the tomdco research page and Zenodo 24970558 failed; this does not establish absence from those sites.

## GitHub discovery

Repository searches (cap 30): "orbit-series tree" in:readme (2, Donahue corpus), "quandle" "Pell" in:readme (2, our repository and Silva fork), "quandle" "hypocentral" in:readme (0), "quandle" "contranormal" in:readme (0).

Code searches (cap 35): "nasybullov-quandle-orbit-series-tree" (5, Toolbloxindex and own); "stabilizer-flag-transfer" (3, no external matches); "orbit series tree" (30, Donahue, Toolbloxindex, original-paper RSS/metadata); "UTTransvection" (35, capped, Donahue and unrelated AxiomMath CFSG transvections); "Pell-number" "reductivity" (9, own). Filename or technique overlap is not evidence of dependence.

Fresh issue searches (cap 40), all returned 0: "555tery" -author:555tery -user:555tery updated:>=2026-12-16; "quandle-orbit-series" with same exclusions/date; "Pokulevskii" with same exclusions/date. These are bounded index searches, not a guarantee of no activity.

## Tomás Correia / Toolbloxindex (existing REL-002)

The [aiXiv paper page 2612.03126](https://aixiv.online/abs/2612.03126) identifies Tomás Correia as author, with Zenodo publication 2026-12-08 and aiXiv indexing 2026-12-09. The [problem record](https://aixiv.online/problems/li-nasybullov-yan-conjecture-on-orbit-series-tree-recognition) lists two claims from this paper: a computer-assisted recognition classification through order 15 with 275 pairs of nonisomorphic realizations, and an infinite height-three construction. Unrestricted recognition remains open. The paper page reports machine review and explicitly notes no expert review or Lean verification yet; no aiXiv reproduction reports or discussion comments were displayed. Do not treat reported machine review as a new independently reproduced result in this registry.

Directly read [portfolio research text](https://github.com/Toolbloxindex/Personal-Portfolio/blob/54168186c76153a65664eafda60981e49c031dcb/content/research/nasybullov-quandle-orbit-series-tree.md), [bibliography](https://github.com/Toolbloxindex/solved-problems/blob/dbba58f0fbe85b04172a8f6af18b8762b9906f8a/research/nasybullov-quandle-orbit-series-tree/paper/references.bib) and [proof overview](https://github.com/Toolbloxindex/solved-problems/blob/dbba58f0fbe85b04172a8f6af18b8762b9906f8a/research/nasybullov-quandle-orbit-series-tree/PROOF.md). No explicit 555tery, Pokulevskii or matching work identifiers in these files. These are the same topic/project as REL-002; add author and publication metadata without a new evidence ID or promotion. The Zenodo PDF itself was not accessible; no claim about every source or later revisions.

## Donahue: BCNW Q5.25 attribution reconciliation (EXT-005)

At pinned revision 4eb2a524aba87e943e79c3c9a5795c235d034c1f, directly read [README, line 22](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/README.md#L22), [paper/main.tex](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/paper/main.tex) and [paper/refs.bib](https://github.com/0thernes/quandle-orbit-conduit-frontier/blob/4eb2a524aba87e943e79c3c9a5795c235d034c1f/paper/refs.bib). README retains explicit prior-work attribution to Danil Pokulevskii and our November 24 equivalent UT_d(F_2) family. No matching name, handle, original issue link or preprint identifier in the fetched TeX manuscript/bibliography. README attribution and archival ledger correction are established, manuscript-level bibliographic incorporation remains unconfirmed. This does not imply plagiarism or that all later versions omit attribution. Update the existing group, not a new citation. No contact or issue posted.

## Outcome

No confirmed new external author, mathematical reuse, citation record or reclassification. Updated REL-002 with author identity and public archive metadata, EXT-005 with pinned manuscript-vs-README scope. Counts remain 14 primary groups / 13 identifiers; 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Search incomplete: capped code results, two inaccessible public pages, no full scientific-database census or proof replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
