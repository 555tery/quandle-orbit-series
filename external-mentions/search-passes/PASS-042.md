# PASS-042 — prime-row descendants, archive discovery and weighted progression constructions

Date: 2026-12-16. Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-040, PASS-041, PASS-036, PASS-028 and EXT-001, EXT-006, EXT-042, EXT-043, EXT-038. Confirmed PASS-041 was already committed; do not duplicate it. Baseline: 72 records, 14 primary groups / 13 external identifiers. Focus on the less explored prime-row research chain, inherited geometry interfaces and independently published weighted-progression constructions. Some author and platform queries deliberately refresh indexed public results.

## Public web queries

Queries actually submitted:
- "Pokulevskii" "quandle" citations (30-day window)
- "555tery" "Behrend" -site:github.com -site:github.io (7-day window)
- "555tery" "Collatz" -site:github.com (30-day window)
- "Pokulevskii" "Pell-Number Filtrations" -site:hexagonmath.org -site:aixiv.online (30-day window)
- "555tery" site:gitlab.com OR site:codeberg.org OR site:bitbucket.org
- "Pokulevskii" site:semanticscholar.org OR site:openalex.org OR site:crossref.org OR site:inspirehep.net
- "555tery" site:huggingface.co OR site:kaggle.com OR site:paperswithcode.com
- "quandle-orbit-series" site:reddit.com OR site:bsky.app OR site:news.ycombinator.com OR site:mathstodon.xyz
- "555tery" "quantum capacity"
- "555tery" "twisted commutator"
- "555tery" "Maran" "van der Waerden"
- "Pokulevskii" "van der Waerden" OR "progression-free"
- "555tery" "Erdős" "prime" -site:github.com
- "Pokulevskii" "quandle" site:mathoverflow.net OR site:mathnet.ru OR site:arxiv.org
- "Robert Barritz" "555tery"
- "65-cell" "Pokulevskii"
- "Barritz" "C-58" Behrend

Reconfirmed existing [Hexagon additive stabilization](https://hexagonmath.org/2612.01373v1), [aiXiv additive stabilization](https://aixiv.online/abs/2612.04320) and [aiXiv Pell](https://aixiv.online/abs/2612.05045) records; catalogue pages return multiple adjacent authors and are not citations. The [Davis Ruzsa announcement thread mirror](https://www.nitter.gq/1337isnot1337/status/2132174692534366707) explicitly shows the Erdős 160 link in our own @EKapov reply, not a new external attribution (previously excluded). Codeberg blocked by robots. Other domain-filter searches did not establish a new attribution; not comprehensive direct searches of every listed database.

## Code searches and direct source checks

GitHub code searches and returned counts (cap 40): "OrdemDaEsperaNosPrimos" (1, own); "ConjecturaDeMaran" (1, own); "mixed-van-der-waerden" (1); "137/240" "Maran" (13, numeric noise and own files); "c4c_behrend_optimal" (7); "BehrendOptimal" (12); "Stage2Certificate.lean" (3). No newly confirmed independent mathematical use. The last query's external geometry-of-numbers log is a filename collision, not established reuse. Known catalogue, mirror and Donahue hits are already accounted for.

- [Dravyansh Sharma's website](https://github.com/dravyanshsharma/dravyanshsharma.github.io/blob/41bfd277a25acfc6ece6e85efe844d8a2fd4cfe3/index.html#L1172-L1175) lists the original Maran/Reddy/Tripathi coauthored mixed van der Waerden paper. Directly fetched the HTML and searched for our name, handle, and Maran. No attribution to our later prime-row work found. This is the original literature, not a downstream citation. EXT-001 already documents Silva's explicit reuse.
- [Svyable BEHREND-RAMSEY.md](https://github.com/Svyable/unsolved-math-lab/blob/a1436bfe5d2cb037e3d936dedde582d2dbdb682c/research/stack-codes-matrix/BEHREND-RAMSEY.md) directly read: the 11 December survey explicitly lists our C-58 declaration and old coefficient 2.665303 alongside Van Horn and other formalizations. It claims no new theorem and proposes auditing existing cores, not actual reuse. Same immutable revision already in EXT-038; not a new record or promotion.

## Weighted torus construction: Robert Barritz

New related literature lead, not a confirmed external mention. [Hexagon record 2612.01403v1](https://hexagonmath.org/2612.01403v1) posted 12 December, lists eight references, none to our work. Directly opened its [source-file listing](https://hexagonmath.org/src/2612.01403v1/files) and [TeX source](https://hexagonmath.org/api/v1/works/2612.01403v1/source?path=Barritz_65_Cell_Torus_v2.tex). Source lines 18–27 date candidate version 2 to 23 November 2026, prior to our registered 30 November C-58 bound, but this is the manuscript's declared date, not an independently verified public release date. Lines 29–43 credit Alpöge's bounded-coefficient avoidance problem, Deng–Tidor–Zhao, and Elsholtz–Hunter–Proske–Sauermann's product method. The paper treats simultaneous avoidance of x+z=2y and x+2z=3y, with area 65/576, a common potential and candidate natural-log leading coefficient 2 sqrt(log(576/65)). The construction uses a fold of three remote cells and rational linear inequality certificates; no explicit dependence on our later two-band construction demonstrated. The source discloses provisional assurance and lack of qualified human examination or mechanical verification of analytic steps. [Zenodo record 24484772](https://zenodo.org/records/24484772) could not be opened, so original public posting date and supplemental archive not verified. Do not claim priority or proof correctness. No new EXT/REL entry; documented here as a screened related paper.

## Outcome

No confirmed new external citation or reuse and no reclassification. 14 primary groups / 13 identifiers; citations 12, reviews 16, acknowledgments 18, secondary 7, related 4, technical 1 = 72. PASS-041 already investigated the m-sequence lead, so it was not repeated without new evidence. No mathematical proof or certificate replay. Search incomplete; blocked Codeberg and inaccessible Zenodo record, limited search coverage. 

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
