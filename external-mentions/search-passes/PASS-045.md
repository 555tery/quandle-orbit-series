# PASS-045 — metabelian Burnside orders, MacHale bibliography and Collatz leads

Date: 2026-12-16. Type: Search.

## Preparation

Read current EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-044, EXT-031, EXT-008, EXT-010 and EXT-009. Baseline 72 records, 14 research-use groups / 13 external identifiers. Selected exact Burnside-order fingerprints and related class-number research instead of repeating the orbit-series queries from PASS-044.

## Public-web searches

Queries submitted:
- "Pokulevskii" "Burnside" OR "Kourovka"
- "555tery" "M(2,16)" OR "2^374"
- "555tery" "20.51" conjugacy
- "metabelian Burnside" "374" 2026
- "Collatz" "single-progression" "defect" Colvin
- "Pokulevskii" "Collatz" "merger" -site:github.com
- "quandle-orbit-series" "Collatz" -site:github.com -site:github.io
- "Danil Pokulevskii" citation -site:github.com -site:hexagonmath.org (7-day window)
- "Aldo Roberto Pessolano" "metabelian Burnside"
- "MetabelianBurnsideOrders" "555tery"
- "Kourovka" "20.51" "conjugacy" December 2026
- "Kourovka" "20.51" "Pokulevskii" OR "555tery"
- "9k+5" "9k+6" Collatz merger
- "COL-161a" Collatz

Previously indexed aiXiv preprints 2612.04320 and 2612.05045 and Delphi Palomar catalogue reappeared. The newer Delphi catalogue's adjacent Kourovka 20.49 entry is attributed to znhjsnb, not to our author. QEDmarket, Qunxing, Thesis and Left to Solve problem pages appeared for 20.51. Directly opened [Open Proof Network's record](https://openproofnetwork.org/problems/kourovka-20-51/): it lists zero recorded attempts, no steward and an open statement, with catalog evidence dated 23 November; this is local registry status, not a verdict on all recent manuscripts.

## Metabelian Burnside orders: Aldo Roberto Pessolano

[Newly screened repository](https://github.com/PianothShaveck/MetabelianBurnsideOrders/tree/5b796565d6fd57460197cf26dd07de9510eb94dc), surfaced via [GitHubHelp](https://githubhelp.com/PianothShaveck/MetabelianBurnsideOrders). Read README, PROOF_CORRESPONDENCE.md and Factors.lean; current main resolved to the pinned revision above. The README gives orders of M(2,16), M(2,25), M(2,27), M(2,32) as 2^374, 5^526, 3^888, 2^2017, and derived-subgroup invariant factors. For exponent 16 it gives C2^29 × C4^50 × C8^47 × C16^24. The order agrees with our earlier computation already documented in EXT-031.

The author's [proof correspondence, origin section](https://github.com/PianothShaveck/MetabelianBurnsideOrders/blob/5b796565d6fd57460197cf26dd07de9510eb94dc/PROOF_CORRESPONDENCE.md#L23-L34) traces the identification proof to his own [signed Left to Solve submission](https://lefttosolve.com/api/submissions/2abb2493d9a6d6731a058444) of 12 December 2026, and gives a source correspondence with the earlier Lean 4.33.1 development. Will Chen's MathOverflow question 485088 is credited. No matching name, handle, review or original issue reference in the inspected files. The exact order is independently computable, and a shared question and finite presentation are insufficient evidence of dependence. No priority claim, no new citation or mathematical-use record; no Lean replay. The linked [Zenodo DOI](https://doi.org/10.5281/zenodo.25133198) could not be opened. The DOI paper and its complete bibliography therefore remain uninspected.

Code searches (cap 30): "MetabelianBurnsideOrders" (5, all returned external results in GigaLean indexes); "Burnside.result16" (0); "2^374" "Burnside" (7, no relevant external result in returned list). GigaLean indexing of Pessolano is not new indexing of our contribution.

## Kourovka 20.51: recent literature and direct source inspection

The [aiXiv problem record](https://aixiv.online/problems/machales-problem-on-odd-class-numbers-of-odd-order-groups) lists ten claims across four publications by Tomás Correia (Toolbloxindex, already known on a different problem). Directly inspected aiXiv records [2612.02283](https://aixiv.online/abs/2612.02283), [2612.02278](https://aixiv.online/abs/2612.02278), [2612.02270](https://aixiv.online/abs/2612.02270), [2612.02666](https://aixiv.online/abs/2612.02666), dated December 5 and 8. These report a finite interval through 100,000,001, asymptotic lower bounds for abelian-kernel Frobenius witnesses and further prime/density-one results, with AI review, but not full resolution. 

Inspected six complete TeX/BibTeX files at [Toolbloxindex main 16f4008](https://github.com/Toolbloxindex/solved-problems/tree/16f400890206e3c0fcb720175dadf808b14df118/research), in the following directories:
- frobenius-kernel-order-bounds-for-prime-class-counts/paper
- frobenius-order-lower-bound-for-norm-prime-class-counts/paper
- odd-conjugacy-class-counts-through-100000001/paper

The three bibliographies cite the original Notebook, Buckley–MacHale, Ferudun, and other relevant sources; the two Frobenius manuscripts also cite earlier papers by Correia. No matching author surname, handle, repository or known external audit author in those six files. The precise Zenodo manuscript corresponding to every aiXiv record was not established by a file hash; the conclusion is restricted to the inspected repository sources and metadata, not all four published versions.

Repository searches (cap 30): "Kourovka" "20.51" in:readme (6); "metabelian" "Burnside" in:readme (7). Read README files of five of the six 20.51 results, excluding already indexed BhavJain07:
- [SohaibAli9/math-research](https://github.com/SohaibAli9/math-research): claims a full computer-assisted solution and O(t log t) order, with Lean proof only for restricted ranges. Read [CLASS_THEOREM.md](https://github.com/SohaibAli9/math-research/blob/main/results/kourovka-20-52/CLASS_THEOREM.md) (blob 97db3b5fe26a5e7cf34fd1cb9f15f9fb5d180303) and [OPUS_AUDIT_20_51.md](https://github.com/SohaibAli9/math-research/blob/main/results/kourovka-20-52/OPUS_AUDIT_20_51.md) (blob b826c2222d8b35df755e37a688ce60b15fc4eed2, 15 Dec). Uses alternating forms over F3 and interval stitching. The audit is AI-assisted, with some multi-hour sweeps only checked via author logs and sampling. No direct attribution in those files; no independent verification of the claimed solution.
- [alexlegeartis/MathNotSlop](https://github.com/alexlegeartis/MathNotSlop/tree/main/results/group-theory/sun-implies-machale): Alexey Kravatskiy's conditional implication from Sun's prime–pronic conjecture, dated 5 December in index. Read README, solution.md and references.bib. No direct attribution or unconditional result established.
- [Justus42/open-conjecture-targets](https://github.com/Justus42/open-conjecture-targets/blob/main/ziele/kourovka-20-51/ZIEL.md): German scouting report dated 26 November, no direct attribution; not a proof.
- [MortisQAQ/kourovka-20-52](https://github.com/MortisQAQ/kourovka-20-52): neighboring question, README cites 20.51 formal statement, no matching attribution.
- [mohui666/math](https://github.com/mohui666/math): Chinese README lists three factor bounds on an arithmetic subproblem; no matching attribution in README. Underlying proof not inspected.

These are potential related works, not confirmed new citations. Neither mathematical validity nor dependence was independently audited. No change to existing EXT-008 and EXT-010.

## Collatz screening

Directly read [jkolantree/BSC Collatz_Recursive_Sufficiency_Audit.md](https://github.com/jkolantree/BSC/blob/main/applications/Collatz_Recursive_Sufficiency_Audit.md) (blob 8ca0659395bfa18bb8bf6ca0450b252a86590fc8). It studies Ansari's recursive-sufficiency induction and cites Barina; no matching handle, surname, repository or COL-161 reference in fetched text. [rStation thread](https://rstation.ai/r/collatz/posts/2) was searched for 555tery and Pokulevskii, both without matches. No inference of absence under other aliases or in other posts. Numerical pattern searches returned older and irrelevant sources; not independent evidence.

## Outcome

No confirmed new external attribution, downstream use or reclassification. 14 primary groups / 13 external identifiers; citations 12, reviews 16, acknowledgments 18, secondary 7, related 4, technical 1 = 72. Newly screened leads retained here rather than added as unconfirmed citations. Search incomplete; inaccessible Zenodo DOI, mutable main links for some inspected files, no full proof replay or exhaustive database census.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
