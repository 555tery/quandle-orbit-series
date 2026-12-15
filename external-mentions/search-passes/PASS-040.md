# PASS-040 — downstream AIRR, archive identifiers and binary-register witnesses

Date: 2026-12-16. Type: Search.

## Scope and preparation

Read the current external mentions index, MAINTENANCE.md and SEARCH_LOG.md, PASS-025, PASS-026, PASS-036 and PASS-039; reviewed SEC-004, SEC-006, SEC-007, EXT-015, EXT-020 and EXT-026. The new emphasis is exact evidence outside the main Behrend corpus, especially second-order references to the AIRR papers associated with our verification of Erdős 128, and exact binary-register witnesses.

## Public web

Search queries (as sent):
- `"555tery" "certificate" -site:github.com -site:hexagonmath.org -site:delphi.science -site:aixiv.org`
- `"Pokulevskii" mathematics -site:github.com -site:hexagonmath.org -site:aixiv.org`
- `"quandle-orbit-series" -site:github.com -site:github.io`
- `"555tery" site:archive.softwareheritage.org`
- `"555tery" site:leanprover.zulipchat.com`
- `"Pokulevskii" site:arxiv.org`, `"Pokulevskii" site:zenodo.org`
- `"555tery" "Erdős 128" certificate`
- `"Danil Pokulevskii" "Geometric Quasiplanar"`, `"Danil Pokulevskii" site:delphi.science`
- `"555tery" "Erdős" site:agenticpapers.app`
- `"555tery" site:openproblemgarden.org OR site:mathoverflow.net OR site:mathstodon.xyz`
- `"Pokulevskii" site:scixplorer.org OR site:researchgate.net OR site:core.ac.uk`
- `"quandle-orbit-series" site:tomdco.com`
- `"6360139/32767" "discrepancy"`, `"0x8423" "10736" "Pääkkönen"`
- `"msequence-exhaustive-windows" -site:github.com`, `"ARR-2026-29E9M584AC9CT82C" "555tery"`

Known records recovered: [aiXiv Q5.7](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-on-extension-closure-of-orbit-series-q), [Pell preprint](https://aixiv.online/abs/2612.05045), [additive stabilization preprint](https://aixiv.online/abs/2612.04320), [Optimization Problems 4c](https://teorth.github.io/optimizationproblems/constants/4c.html), [Delphi Palomar catalogue](https://delphi.science/?q=source%3Apalomar), and Cairn C-58. The Delphi listing of Geometric Quasiplanar Graph Theorem belongs to a different author, not Pokulevskii; the adjacent author match is the already indexed historical Behrend entry. DOI https://doi.org/10.5281/zenodo.24970558 could not be opened; no claim about its contents. No new confirmed attribution from web results. Domain-filter searches are not direct comprehensive access to the corresponding databases.

## Source-code and repository searches

GitHub code queries and result counts, before filtering: "2683148454825" (1, own); "21537109" "246898346" (408 timeout); "COL-161a" "14596" (1, own); "github-555tery-quandle-orbit-series-114" (2, own and known AIRR); "8ec30758cead60a42d72e5df17a99152e5d128c9" (8, known GigaLean, Donahue and VibeRegistry); "msequence-exhaustive-windows" (2, own); "ARR-2026-23V2TB4BYA9GZBG2" (34); "ARR-2026-29E9M584AC9CT82C" (25); "6360139" "32767" (30, cap and noisy numeric matches); "0x8423" "10736" (30, cap, candidate below); "37955f09e48d5f3d50c9a1654e8fb97ba5163cd9fec6b94410613e3eafc7078e" (1, own).

Repository queries: "Riesz" "Pääkkönen" in:readme (0); "m-sequences" "discrepancy" in:readme pushed:>=2026-12-01 (8, including alexanderlvdi and alchemist2014); "Collatz" "John-Colvin" in:readme (0); "Palomar" "GigaLean" in:readme -user:ricfulop (0). No independent proof replay.

## Candidate: alexanderlvdi, binary m-sequences

[Initial public repository commit](https://github.com/alexanderlvdi/verified-results/commit/8eb6ab945797b23107ad87998d82a8cb5ff50fb2), dated 2026-12-02T01:42:28Z by GitHub commit author timestamp. At [indexed revision 5c77d5e, README](https://github.com/alexanderlvdi/verified-results/blob/5c77d5ed3de1b2e8c60834b91a8c77d37245c1c8/08-mseq-degree-discrepancy/README.md) and [witnesses.json](https://github.com/alexanderlvdi/verified-results/blob/5c77d5ed3de1b2e8c60834b91a8c77d37245c1c8/08-mseq-degree-discrepancy/witnesses.json), the exact witness k=15, polynomial 0x8423, r=10736, Delta=6360139/32767 matches the earlier degree-15 example explicitly credited to 555tery in [alchemist2014's comment](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7318927792), created 2026-12-01T17:12:26Z. The difference is 8h30m02s. Our [degree-28 result](https://github.com/lefttosolve2/open-math-agents/pull/155507#issuecomment-7289161654) was posted 2026-11-30T19:17:51Z, but is a different result.

Read the current candidate README and witness file and first 3,000 characters of verify.py; the candidate attributes the problem to Pääkkönen, uses a prefix-sum verifier, states the finite-k scope correctly, and includes separate k=13 and k=15 witnesses. No explicit attribution to our work in the inspected material. The coinciding witness is computationally discoverable, so the temporal order and numerical match do not establish reuse. No inference of plagiarism or priority. No new EXT or REL record; preserve as an unconfirmed lead in this pass. The exact timestamp of our original degree-15 submission was not located; the dated review establishes its public discussion by Dec 1. No new verification executed.

## Second-order AIRR links

SEC-006 documents the existing AIRR registry's explicit link to our certificate replay, not a result attributed to us in Eriksson's papers. Read these pinned sources:
- [Jotanune RELATED_WORK](https://github.com/Jotanune/erdos-128-formalization/blob/f13d9b0ba111dbfcd89184e998e3f05978ce963f/RELATED_WORK.md), [HISTORICAL_REVIEW](https://github.com/Jotanune/erdos-128-formalization/blob/f13d9b0ba111dbfcd89184e998e3f05978ce963f/HISTORICAL_REVIEW.md), [ACKNOWLEDGMENTS](https://github.com/Jotanune/erdos-128-formalization/blob/f13d9b0ba111dbfcd89184e998e3f05978ce963f/ACKNOWLEDGMENTS.md) and [hybrid research log](https://github.com/Jotanune/erdos-128-formalization/blob/f13d9b0ba111dbfcd89184e998e3f05978ce963f/current_release/HYBRID_ERIKSSON_GLOBAL/RESEARCH_LOG.md). Javier Núñez Gallego-Albertos explicitly credits Lluis Eriksson's non-edge and matching-intersection methods and permutation counter, and ashnewmanjones for adapted Lean code. No attribution to our replay identified.
- [BeaconLight Research / Drew Garman, attribution](https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027/blob/5745c3fc8afd329a3ec23d8184e6d2970a5374a5/2027-02-erdos-128/verifier/r11_eriksson_fusion/ATTRIBUTION.md) and [TeX source](https://github.com/BeaconLight-Research/beaconlight-lean4-preprints-2027/blob/5745c3fc8afd329a3ec23d8184e6d2970a5374a5/2027-02-erdos-128/main.tex). Explicit Eriksson-derived constraint fusion; no attribution to our contribution in the checked files. The repository path says 2027, so no publication date or priority inferred from path.
- [ymkaddur CSP-0151](https://github.com/ymkaddur/computer-science-problems/blob/cc8c6f4cd88d54d02a515f5484d053aa15e8122d/problems/CSP-0151.md), dated Dec 11, references Eriksson's reported 251/10000 bound. It does not identify our work.
- Both AIRR paper texts [23V2TB4BYA9GZBG2](https://github.com/arr-research/arr-research.github.io/blob/17b32c8158f56c50292d57a7a2aed45ca90099b0/papers/2026/12/23/ARR-2026-23V2TB4BYA9GZBG2/paper.md) and [29E9M584AC9CT82C](https://github.com/arr-research/arr-research.github.io/blob/17b32c8158f56c50292d57a7a2aed45ca90099b0/papers/2026/12/29/ARR-2026-29E9M584AC9CT82C/paper.md) searched for name, handle, repository and replay references in fetched text. No direct attribution to our check located. These are links to the work we reviewed, not evidence that the downstream authors depend on our verification.

## Outcome

No confirmed new citation, use or reclassification. Counts unchanged: 14 primary groups / 13 external identifiers; 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. One unconfirmed exact-witness lead, no evidence of dependence. One code query timed out and two reached their caps; Zenodo DOI unavailable. No exhaustive archive census or proof replay.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
