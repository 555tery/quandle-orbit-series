# PASS-055 — formal dependency surfaces, independent Roth input and direct registry checks

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and excerpts of PASS-054, PASS-048 and PASS-036. Read SEC-004, SEC-007, EXT-043, EXT-003, EXT-004, EXT-025 and EXT-046. Baseline 72 records, 14 research-use groups / 13 external identifiers. Shifted to formal imports and manifest searches, independently sourced analytic inputs, direct catalogue API attempts and direct discussion timelines. Broad search repeated only for newly indexed material or additional language variants.

## Public web and catalogue queries

Fast queries actually submitted:
- "Pokulevskii" OR "Pokulevskij" mathematics "quandle" citation -site:github.com -site:hexagonmath.org -site:aixiv.online (7 days)
- "555tery" "Behrend" "certificate" -site:github.com -site:teorth.github.io -site:delphi.science (7 days)
- "555tery" "GigaLean" OR "Lean" site:huggingface.co OR site:lean-lang.org
- "555tery" "Collatz" "adjacent" -site:github.com -site:teapawt.org
- "Pokulevskii" "quandle" site:mathnet.ru OR site:zbmath.org OR site:openalex.org
- "Bush Turkey Labs" "38/125" Behrend

Slow queries:
- "Pokulevskii" OR "Pokulevsky" OR "Pokulevskiy" "tic-tac-toe" mathematics citation
- "Покулевский" "крестики-нолики" Левашов математика
- "0009-0005-9873-1294" -site:github.com
- "555tery" "quandle" site:mathoverflow.net OR site:mathstodon.xyz OR site:leanprover.zulipchat.com

The fast batch returned [Eriksson's Swedish research/business site](https://erikssonai.se/) with citations to his own AIRR works by other researchers, including Correia; the listed topics are not evidence of use of our Erdős 128 verification or quandle work. No new attribution from that result. The slow batch recovered the already indexed [Levashov 2024 publisher HTML](https://www.nvjournal.ru/article/721-sozdanie-prilozheniya-uslozhnennie-krestiki-no/), our own [Hexagon additive stabilization preprint](https://hexagonmath.org/2612.01373v1), [aiXiv Q5.25](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25), and original/related quandle papers. The borowiecki.dev arXiv mirror is a copy of Li–Nasybullov–Yan's Dec 2 paper, not a new reference to our later work. No new journal citation or downstream attribution established; the older coauthor citation remains EXT-046. No PDF examined in this pass; results were based on publisher HTML, indexed abstract/metadata and GitHub source. Domain-restricted search is not an exhaustive direct database query.

### Direct GigaLean API attempt

Read [project README](https://github.com/ricfulop/mit-cba-gigalean/blob/main/README.md), blob a519a7f773b4979a236178abc573a80869470a06, and [our indexed repository directory](https://github.com/ricfulop/mit-cba-gigalean/blob/main/directory/by-repo/555tery__palomar-formalization.md), blob f5650ea71aec24c37e090e3028d2ee5632aab8a2. The directory retains the already indexed revision 8ec30758, three files and palomar_registry provenance (SEC-004). The README describes type search and SHA-pinned proof chaining; these capabilities do not demonstrate that our proof has been imported into another theorem.

Attempted four direct read-only API URLs based on README:
- https://api.gigalean.org/api/v1/typesearch?q=erdos142_leading_constant_improvement&limit=10
- https://api.gigalean.org/api/v1/search?q=555tery&limit=20
- https://api.gigalean.org/api/v1/decls?repo=555tery%2Fpalomar-formalization&path=C96%2FSolution.lean
- https://api.gigalean.org/api/v1/researchers?q=Pokulevskii&limit=10

All four inaccessible via web tool; no inference about zero usages or training on the indexed files. No proof bundle downloaded, no API mutation.

## GitHub formal import discovery

Code search, cap 25, exact queries:
- "555tery" "import" language:Lean -user:555tery: 5, all Donahue projects. Read all five returned source files, see below.
- "C96.Geometry" -user:555tery: 1, unrelated VR JSX file path.
- "C96.Solution" -user:555tery: 25, capped, unrelated security training SQL and text filenames; not proof imports.
- "quandle-orbit-series" path:lakefile.lean -user:555tery: 0.
- "quandle-orbit-series" path:lake-manifest.json -user:555tery: 0.
- "38/125" "roth_eventual_of_constant": 1, our EXT-043 record.
- "30409/100000" "roth_eventual_of_constant": 2, our EXT-042 and EXT-043 records.

Counts describe returned indexed results, not full corpus. In particular known external certificates are not all retrieved by these exact queries, demonstrating indexing limitations. False-positive file contents were not exhaustively audited.

### Donahue formal comparison surfaces: EXT-004
- **Additional formal comparison surfaces (PASS-055, checked 2026-12-17):** [PalomarTiltedUnified Challenge, lines 50–54](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lean/palomar_tilted_unified/Challenge.lean#L50-L54) and [PalomarMultiSpeciesChain Challenge, lines 46–50](https://github.com/0thernes/erdos-142-atlas/blob/961b89fe1122cb024f45c682d0fd2b4b58e5863a/lean/palomar_multispecies_chain/Challenge.lean#L46-L50) explicitly identify our historical natural-log coefficient 2.219010 in comments comparing proposed rates 0.559323 and 0.559472 with earlier bounds. The actual targets are closed rational inequalities using exponential Taylor sums; neither imports our theorem nor proves the construction or the integer transfer in these declarations. These two source blobs (20d90b6023ca15e84e4d5b83585c053fd01677c7 and 4ad0c0564a0588efe966695e0bdef72c596a275d) are pinned at the Dec 16 atlas revision; their initial publication dates were not established. The previously indexed [TenFrontiers comparison theorem](https://github.com/0thernes/erdos-142-ten-frontiers/blob/2e1c2c3350331caa8923576c8d8289872064b825/PalomarSolution.lean#L343-L348) remains in the Dec 16 revision; [VerifyAxioms.lean](https://github.com/0thernes/erdos-142-ten-frontiers/blob/2e1c2c3350331caa8923576c8d8289872064b825/VerifyAxioms.lean#L210) also names the same declaration. No new proof dependence or independent replay; these comparisons do not supply another primary-use group beyond the separately documented modified-operator and witness reuse.


Additionally read [PalomarChallenge.lean](https://github.com/0thernes/erdos-142-ten-frontiers/blob/2e1c2c3350331caa8923576c8d8289872064b825/PalomarChallenge.lean#L158) and PalomarSolution.lean. They retain the previously indexed exact integer inequality 10522^2*250^3 > 73^3*64000^2 and the Elsholtz–Roth 3D block, not a new extension of our two-band construction. The revision is dated Dec 16 15:16:15 UTC; commit message records Zenodo DOI 10.5281/zenodo.25295448, not independently checked. Attempt to fetch TenFrontiers/ElsholtzRoth.lean at the same revision returned 404; not treated as absence of the theorem.

### Separate Roth source and conditional transfer: EXT-025
- **Exact conditional endpoint and separate Roth input (PASS-055, checked 2026-12-17):** [AdjacentErdos160/Erdos160Subquarter.lean, lines 220–238](https://github.com/0thernes/erdos142-subquarter-ghost-erdos160/blob/a0279423a5b5e4befba3c22db69d6ca332beda7f/AdjacentErdos160/Erdos160Subquarter.lean#L220-L238), pinned Dec 15 revision, names the 555tery draft's 2/11 as benchmark and explicitly points to c0ldzy17/roth-subquarter as the source matching subquarter exponents. The formal theorem takes GeneralRothUpper as a hypothesis, imports the project's IntervalExtremum, and uses the two-thirds prefix and integer-root/logarithm monotonicity, not our 2/11 proof. The separate [c0ldzy17 README](https://github.com/c0ldzy17/roth-subquarter/blob/main/README.md) claims all fixed s<1/4; [CheckedQuarter.lean](https://github.com/c0ldzy17/roth-subquarter/blob/main/R3/CheckedQuarter.lean), blob 6905d8110065116d8c1ef32d11b2a0e35745fa2a, imports R3.QuarterClosure and R3.PaidEpochRich. Its [pinned verification record](https://github.com/c0ldzy17/roth-subquarter/blob/cc026e0360d8784eb2946418d7cdb51074fe3eab/VERIFICATION.json) reports successful checking on 28 November at 12:12:46 UTC, before our Dec 14 draft; the pinned repository revision is dated Nov 28 12:34:27 UTC. This is a separate reported result, not a local replay or independent verification here, and the Donahue endpoint is not a verified end-to-end import of that package. No demonstrated dependence on our result. Retain the Hunter attribution of the general transfer and the benchmark-only classification of EXT-025.


The separate Roth README reports 221 replayed modules and 3139 audited declarations, with only the three standard axioms at both root declarations. This is author-reported verification. The imported modules were not recursively audited or replayed; no priority or correctness determination. The conditional Donahue theorem must not be conflated with a complete formal composition of the two projects or an advance based on our proof.

## Commit and discussion history

Global commit searches (cap 25, committer-date descending):
- "555tery" committer-date:>=2026-12-17: zero returned.
- "Pokulevskii" committer-date:>=2026-12-15: three returned, all previously known Donahue attribution commits for BCNW Q5.25: [0dbe1a0](https://github.com/0thernes/0thernes-research-archive/commit/0dbe1a05b0a03afc35967acdeebd35ff1ff5a372), [0c5346c](https://github.com/0thernes/0thernes-research-archive/commit/0c5346cf05c85ed8378df813a1e86dd2fdb7af34), [da72f7e](https://github.com/0thernes/quandle-orbit-conduit-frontier/commit/da72f7e97386b88454c5f0d107863a97e16cc315). Search metadata inspected; no new paper or independently attributed group.
- "C-58" "Behrend" committer-date:>=2026-12-15: zero returned.

Directly fetched discussion timelines of our [#78](https://github.com/555tery/quandle-orbit-series/issues/78) (77 returned comments), [#116](https://github.com/555tery/quandle-orbit-series/issues/116) (247), [#14](https://github.com/555tery/quandle-orbit-series/issues/14) (9) and [#113](https://github.com/555tery/quandle-orbit-series/issues/113) (87). Filtered by external author and comment creation date >= Dec 14; no returned matching new external replies. Older evidence remains indexed. The API result is a snapshot, not proof of no future or unreturned comments; no new comment posted.

## Outcome

Supplemented existing EXT-004 and EXT-025 with precise source-level benchmark and dependency evidence. No new independent use group or citation group and no reclassification. Counts: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limits: GigaLean API access failed, one specific Lean file path returned 404, code search caps and incomplete indexing, no recursive proof dependency audit or independent Lean replay. No claim of exhaustive coverage.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
