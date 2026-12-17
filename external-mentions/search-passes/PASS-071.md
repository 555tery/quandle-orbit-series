# PASS-071 — binary-register follow-up, shared analytic references and bibliographic fingerprints

Date: 2026-12-18 (local date). Type: Search.

## Preparation

Read current EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md tail, PASS-070, PASS-061, PASS-040, PASS-052 and EXT-014/015 (some long tool outputs truncated). Baseline 74 records, 14 research-use groups / 13 author/project identifiers. Focus on the less frequently monitored discrepancy research, external discussion history, shared analytic inputs and bibliographic discovery. Recent surname queries deliberately refreshed for new indexed citations; not counted as new evidence merely when an existing result reappears. No Undermind used.

## Public web queries actually submitted

Slow batch (recency where indicated):
- "Pokulevskii" "quandle" after:2026-12-17 (3 days)
- "555tery" "Lean" "certificate" after:2026-12-16 (3 days)
- "Danil Pokulevskii" -site:github.com -site:hexagonmath.org -site:aixiv.online -site:aiproofwatch.com -site:mathworld.wolfram.com (14 days)
- "Pokulevskii" "quandle" site:ncatlab.org OR site:en.wikipedia.org OR site:mathoverflow.net
- "Pokulevskii" "quandle" site:mathgenealogy.org OR site:mathscinet.ams.org OR site:zbmath.org
- "555tery" "Behrend" site:erdosproblems.ai OR site:projectforty2.com OR site:mathfell.com
- "quandle" "Pell" "orbit depth" -site:hexagonmath.org -site:aixiv.online
- "Dugongue" "ManinGanzHexagonPaths" -site:github.com
- "Pääkkönen" "degree discrepancy" "Johnson" m-sequences
- "m-sequences" "degree discrepancy" "primitive" "Riesz" December 2026
- "quandle" "normal closure" "repeated differences" -site:hexagonmath.org -site:aixiv.online
- "555tery" "BehrendCertificate.main_result"
- "555tery" "Palomar" "formalization" site:zenodo.org OR site:datacite.org OR site:hal.science

Returned own Hexagon preprints (including self-citation of first in Pell paper), existing MathWorld indexed text (SEC-009), AI Proof Watch pages (SEC-008), aiXiv second abstract with Discuss (0) (SEC-003), Optimization Problems 4c historical record and Palomar verification (EXT-003), Delphi impact page (SEC-005), Cairn old snapshot (PASS-070), and our own social reply in Davis's Ruzsa discussion. No new external scholarly citation or use established. Search-domain exclusions did not reliably filter known domains. MathGenealogy and MathSciNet blocked by robots. Direct OpenAlex title API query (same as PASS-052, refreshed for possible new indexing) again returned access error, not a zero-result response. Durham seminar archive hit refers to Szymik's Artin–Schreier quandles (March 2025) and a different seminar on Pell equations; not a citation.

## Binary-register and formal-source follow-up

GitHub repository search (cap 25):
- "m-sequence" "degree discrepancy" in:readme pushed:>=2026-12-12: 0.
- "Riesz" "Rojas-León" in:readme: 1 (ganzijie1/goldbach).
- "Carlitz" "A002067" in:readme: 0.
- "quandle" "normal closure" in:readme pushed:>=2026-12-15: 0.

Direct main checks and discussion history:
- alchemist2014/msequence-exhaustive-windows main 82662146fea4f71e32917b6c732f99fa6620db51, Dec 1 17:00:39 UTC, unchanged relative to recorded EXT-015. Retrieved issue #1 comments (2 returned); latest 2 Dec 01:23:48 UTC is the already indexed [conditional coefficient improvement](https://github.com/alchemist2014/msequence-exhaustive-windows/issues/1#issuecomment-7331657041), which uses our Riesz product and changes cutoff from floor(sqrt(k)) to floor(k/(log k)^2). No comments dated 17 Dec or later. No new proof review or theorem.
- fv2fm2z7rk-droid/An-Empirical-Square-Root-Law-for-the-Degree-Discrepancy-of-Binary-m-Sequences main bd3d1938a330eb40be39957628c0baaac0c42faa, Nov 11 15:37:25 UTC. Issue #1 returned one comment, [Jamar Johnson's review clarification](https://github.com/fv2fm2z7rk-droid/An-Empirical-Square-Root-Law-for-the-Degree-Discrepancy-of-Binary-m-Sequences/issues/1#issuecomment-7319133105) on Dec 1, not by the original paper author. No fresh reply or evidence of manuscript adoption. Search surfaced the [arXiv combinatorics mirror](https://www.arxiv.symmetricfunctions.com/date/2026-11-11) and [November arXiv number theory listing](https://arxiv.cnoctave.top/list/math.NT/2026-11?show=2000&skip=0), identifying Pääkkönen's original paper arXiv:2611.15635. Direct abstract open failed. Original paper metadata is not a citation to our later results.
- [ganzijie1/goldbach README](https://github.com/ganzijie1/goldbach/blob/ae71c07e18f3e4008d346353cbe21807dc043ef9/README.md), pinned main Nov 28 16:42:03 UTC, blob 21b769b822ec8bfd192219f3abfc038f3443f064. Fetched README screened for Riesz, Rojas-Leon, Pääkkönen, 555tery, Pokulevskii. It discusses Goldbach sieve and Fourier/tensor methods, with Rojas-Leon independence in an unrelated analytic context at line 4196. Shared references do not establish use of our discrepancy proof; the pinned main also predates our later public analytical submission. No claim of proof independence across every file. No new attribution.
- No new evidence supporting the PASS-040 alexanderlvdi witness provenance lead was found by these searches; not re-counted.

## Outcome

No new confirmed external citation, reuse, new group or reclassification. Registry counts unchanged: 74 total; 14 research-use groups / 13 identifiers, 12 citations/comparisons, 16 reviews, 18 acknowledgments, 9 secondary, 4 related, 1 technical. Only report and navigation updated. Limits: blocked MathGenealogy/MathSciNet, OpenAlex API and original arXiv abstract inaccessible, bounded repository search and selected comment threads, no full bibliography or proof replay. No exhaustive coverage claim.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
