# PASS-050 — manuscript-level witness attribution, social mirrors and recent project follow-up

Date: 2026-12-16 UTC (2026-12-17 local time). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-046–049, EXT-004, EXT-005, EXT-022, EXT-026, EXT-037, REL-002 and SEC-003. Baseline 72 records, 14 research-use groups / 13 external identifiers.

## Public web and social discovery

Searches included Pokulevskii / Pokulevsky / Покулевский plus mathematics, quandle, Collatz and Behrend; 555tery plus mathematics and proof; quandle-orbit-series outside GitHub; Palomar ID PALOMAR-2026-12-13-000020; domain filters for MathOverflow, Erdős Problems, Lean Zulip, Wolfram MathWorld and social mirrors; Alex Gu / Kawane attribution. Recent windows of 7 and 30 days were used for several queries. Returned already known Hexagon and aiXiv listings and the Optimization Problems 4c catalogue. Erdős Problems blocked by robots; aiXiv Q5.25 page could not be opened. No new scholarly citation confirmed from the general web returns.

- [gitwal mirror, Dec 3](https://gitwal.com/mentions?before=2026-12-03T21%3A02%3A12.000Z) indexes the @EKapov post pointing to our issue #113. [Dec 13 Ruzsa discussion mirror](https://www.teapawt.org/1337isnot1337/status/2132174692534366707) shows @EKapov linking our Erdős 160 work as a development of Davis's result. These are reproduced project announcements, not independent mathematical citations or reverse dependence. No new record.
- [Optimization Problems 4c](https://teorth.github.io/optimizationproblems/constants/4c.html) retains the historical 73/250 result and Palomar verification. It now lists several later unrefereed row-memory estimates. [Donahue signed asymmetric README at febcccef](https://github.com/0thernes/erdos-142-behrend-4c-signed-asymmetric/blob/febcccef2cf25cbdfd5fcc5c0aaf8d6cf85f99c0/README.md) reports C4c < 2.505332346, explicitly building on Gu, Kawane and Donahue's row-memory refinements. No evidence of our specific witness as an input in this README; the direct Gu package README request returned 404. Do not claim transitive dependence on us.

## GitHub searches

Global code searches (cap 40): "quandle-orbit-series" (40), "Danil Pokulevskii" (40), "555tery2026" (33), "PALOMAR-2026-12-13-000020" (10). Returned known Donahue, srikant07-dev, optimizationproblems, bounds-ledger, VibeRegistry, mvanhorn, Cunningham and related projects. Capped lists not exhaustive. Global issue queries for 555tery, quandle-orbit-series, Pokulevskii and EKapov with -user:555tery and updated:>=2026-12-16 yielded mostly known work-coordination and self-authored related-work outreach. The repository-owner exclusion does not exclude comments or posts by 555tery elsewhere.

## Additional primary documents for EXT-022

- **Manuscript-level evidence, checked 2026-12-16 UTC (17 December locally), PASS-050.** Donahue's [*One-sided interpolation for a two-state progression-free construction*](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/one_sided/margin.tex), dated 12 December, explicitly cites D. Pokulevskii (555tery) in bibliography item P and credits Deldor14 for the reflected two-state geometry. The author retains our fixed displacement, grid and witness and reports that signed slopes reduce the interpolation allowance from 20 to 2; exact rational integration of 4,227,201 nodes gives the subeigenvalue 0.58050964981133 and conditional base-two coefficient below 2.505367111909. Directly read [README](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/one_sided/README.md), TeX and [Margin.lean](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/one_sided/Margin.lean). Lean checks scalar consequences and rational inequalities (`signedNode`, `exactNode`, `minimumAt`, `decimal`), not the full witness scan, calculus or geometric/integer transfer. The [separate two-sided study README](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lab/two_sided_tower/README.md), also dated 12 December, expressly builds on our fixed operator and reports spectral-radius interval [0.580509649939320, 0.580509661883028], width 1.1943708e-8, and conditional coefficient below 2.505367111401. These are additional pinned documents for previously recorded issue-level evidence, not distinct research-use groups or new current records. No independent Lean or numerical replay in this pass. Cross-reference EXT-004.


## Other checks

- [Colvin, Results/40-JointRanks.lean](https://github.com/John-Colvin/By-The-Numbers/blob/main/Results/40-JointRanks.lean), blob 0c99c4e95623c834f022b4a25a20548dd35bd63a: read source, which explicitly credits E. Y. Chang's arXiv:2603.11066v7 for the joint uniform-lift kernel. Rank sequence 9,3,2,1 is stated for powers of the explicit 36-state matrix. No evidence in this file of dependence on our COL-161a. Existing EXT-026 remains valid; no exhaustive audit of the repository inferred.
- [PianothShaveck/MetabelianBurnsideOrders issue 1](https://github.com/PianothShaveck/MetabelianBurnsideOrders/issues/1) is our own related-work outreach; direct comment retrieval returned none. No external reply established.
- [innov8ion issue comment on #570](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/issues/570#issuecomment-7756544175) coordinates around our Uniform Bombieri–Lang verification. [PR #587](https://github.com/1337isnot1337/alpoge-lean-deobfuscated/pull/587) by innov8ion was merged 16 December and independently checks the published Relative abc B and Uniform Bombieri–Lang statements at a specified revision. Not evidence of a new original theorem derived from ours. Existing EXT-037 retained.
- [Toolbloxindex pinned article TeX](https://github.com/Toolbloxindex/solved-problems/blob/e8df6689e4dcd5ad119c716fd34112bfa1ef3595/research/nasybullov-quandle-orbit-series-tree/paper/nasybullov-quandle-orbit-series-tree.tex) thanks Donahue for an order-six example; no direct 555tery/Pokulevskii reference. No demonstrated mathematical dependence on our work in inspected source. REL-002 unchanged.
- [Donahue Dec 14–15 outreach notes, section 3](https://github.com/0thernes/0thernes-research-archive/blob/e932098c380e5260a20a49f41c10b378a757ce06/discoveries/0TH-DISC-013_erdos-142-dec14-beyond-frontier/OUTREACH_NOTES_2026-12-14.md) acknowledges prior-work attribution on BCNW Q5.25 part 2 and Palomar verification. This is a further documentary acknowledgment within existing EXT-005/004, not new proof dependence or evidence that a draft message was sent.

## Outcome

Additional manuscript-level evidence for already documented research-use group EXT-022. No new independent group, citation record or reclassification. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limited search indexing, capped GitHub results, inaccessible primary Gu package README and aiXiv page, no independent certificate or theorem replay. The results are not exhaustive.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
