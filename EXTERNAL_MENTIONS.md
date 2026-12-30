# External mentions and citations

Last checked: 2026-12-31 (local date; search through PASS-148, registry update MAINT-005). Maintained registry of external references to Danil Pokulevskii / @555tery and the mathematical research in this repository, including separately qualified earlier coauthored publications.

This is the root navigation index; follow each stable ID for its complete evidence and qualifications. This is an evidence index, **not a claim of peer-reviewed priority or correctness**. Entries distinguish explicit attribution, reported independent checking, reuse, bibliographic citation, priority of a public claim, and mere topic overlap. AI-assisted external checks are identified as such. Pinned GitHub links preserve the observed version; a new commit is not a new independent citation. Self-authored posts, mirrors, and multiple repositories by one author are not counted as additional independent authors. Search is incomplete (GitHub indexing, result caps, and intermittent API limits).

Classification revised: 2026-12-16. **Headline metric: 21 documented research-use groups (19 external author/project identifiers).** This is a conservative count of evidence groups, not independent research teams, theorems, or peer-reviewed citations. Other mentions remain accessible but excluded from this headline metric.

| Category | Records |
| --- | ---: |
| Research impact — documented reuse / extensions | **21** |
| Citations, benchmarks and priority records | 21 |
| External reviews of our work | 19 |
| Acknowledgments of our contributions / reviews of others | 21 |
| Secondary reproductions and indexing | 18 |
| Related projects without confirmed citations | 4 |
| Non-mathematical contributions | 1 |
| **Total evidence records** | **105** |

The 82 records in sections 1–4 comprise 67 EXT and 15 REV records; the former 22 distinct author/project identifiers within EXT are a historical aggregate, not the headline impact count. A mixed record belongs to only one section.

## 1. Research impact — documented reuse and extensions

Primary category. A source must explicitly use our result, construction, proof technique, parameter set, or algorithm in a subsequent mathematical investigation, or develop it into a further result. Mere comparison with a bound, verification of the original statement, a promise to cite, or praise does not qualify. The external claim can be conditional or unrefereed; its limits remain in the evidence file.

**21 records.**

| ID | External author / project | Topic | Evidence / scope |
| --- | --- | --- | --- |
| [EXT-001](external-mentions/EXT-001.md) | igor9silva | Erdős 142, first increase and prime-row arguments | Uses upper/lower strategies and shifted-progression arguments; develops prime-row results |
| [EXT-002](external-mentions/EXT-002.md) | ogawa-tdu | Erdős 142, planar reducible sets | Varies our two-band construction to obtain a new area |
| [EXT-005](external-mentions/EXT-005.md) | 0thernes / Alexander Stephen Donahue | Tropical packing, racks, quandle orbit questions | Uses rack/quandle/packing research as a starting point; not every cited theorem depends on ours |
| [EXT-009](external-mentions/EXT-009.md) | 1337isnot1337 / Cinna Davis | Collatz adjacent reduction, sparse generators and merger obstructions | Uses adjacent-pair reductions and sparse generators in further Collatz investigations |
| [EXT-022](external-mentions/EXT-022.md) | sngbm87 (Donahue project collaborator) | Behrend two-state displacement and witness | Reuses displacement/witness to derive conditional refinements |
| [EXT-023](external-mentions/EXT-023.md) | srikant07-dev | Erdős 142, two-state construction | Reuses parameters and witness in quantitative transfer and modified displacement |
| [EXT-024](external-mentions/EXT-024.md) | Dugongue / MathProofs | Quandle orbit-series stabilization and decidability | Uses normal-closure towers and repeated differences in decidability research |
| [EXT-026](external-mentions/EXT-026.md) | John-Colvin | Collatz COL-161a, single-progression positive defect decompositions | Extends COL-161a to individual residue classes |
| [EXT-035](external-mentions/EXT-035.md) | Deldor14 | Behrend two-state witness | Uses our fixed witness and reduces interpolation allowance from 20 to 18, improving the reported bound |
| [EXT-004](external-mentions/EXT-004.md) | 0thernes / Alexander Stephen Donahue | Erdős 142, Behrend leading constant and two-state operator | Uses our five-strip architecture in a modified operator with a reported strictly improved spectral bracket; conditional transfer |
| [EXT-006](external-mentions/EXT-006.md) | mvanhorn / beat-alphaevolve | Behrend optimized two-band family | Generalizes our exact block and explicitly calibrates at k=3/5; same optimum as EXT-002, no separate discovery claim |
| [EXT-015](external-mentions/EXT-015.md) | alchemist2014 | Pääkkönen binary-register degree discrepancy | Extends our Riesz-product argument by changing frequency cutoff, conditionally doubling the asymptotic coefficient; finite-instance replay separately documented |
| [EXT-042](external-mentions/EXT-042.md) | CubeJerry | Erdős 142, six-width blocks | Adapts our C-58 finite-field, grid-counting and analytic transfer; successive reported Lean densities 3/10 and 30409/100000, further ordinary-proof effective base 0.30411155 |
| [EXT-043](external-mentions/EXT-043.md) | Bush Turkey Labs | Erdős 142, unshifted 38/125 grid | Extends CubeJerry's earlier geometry checkpoint and explicitly reuses our C-58-derived transfer; reported kernel replay of density 38/125 and eventual lower bound |
| [EXT-050](external-mentions/EXT-050.md) | autonomy414941 / Truth Mines | Erdős 160 thin-shell coloring | Adapts our Lean modules for two stronger exponents 32/43 and 23/31; both merged with compiled CI audits |
| [EXT-056](external-mentions/EXT-056.md) | RO-BURa | Optimal packing of 24 disks | Explicitly adapts our 21–23 coupled count–angle–residual search for new n=24 candidate; implementation and logs checked, proof not replayed |
| [EXT-025](external-mentions/EXT-025.md) | 0thernes / Alexander Stephen Donahue | Erdős 160 digit-stamp and center-selection structure | Uses registered proof ingredients for reflection/score, family-only and stamp/palette compression obstructions, plus finite witness lineage to 138/258 colors and independently checked 3AP-free repairs 139/265; independent hosted Lean replay recorded |
| [EXT-059](external-mentions/EXT-059.md) | yhay81 / Left to Solve | Biquandle automatic nondegeneracy, FIKM 10B → free object | Uses our fixed-pair transport lemma for a different term-algebra quotient construction; merged Lean proof, statement/novelty review pending |
| [EXT-062](external-mentions/EXT-062.md) | loning / Lean4Human | Weiss half-spanning graphs, odd prime-power circulants | Explicitly generalizes our prime-order modular orbit-counting argument; new necessary condition, source-reported Lean verification and independent finite replication |
| [EXT-054](external-mentions/EXT-054.md) | Ngoc Anh Khoa Doan / Collatz Walls | Collatz barriers and rational-cycle construction | Published survey catalogues 276 statement rows; derives additional odd-run/valuation and asymptotic properties from our primitive rational-cycle family; earlier automaticity acknowledgment retained |
| [EXT-063](external-mentions/EXT-063.md) | mkwatson / Mark Watson | Green Problem 25, restricted within-class sums | Explicitly adapts our #160 thin-shell multiscale geometry to a subpower upper bound; adds averaged two-cost centre selection; source-reported Lean/Nanoda checks |

## 2. Citations, benchmarks and priority records — no demonstrated downstream reuse

Explicit bibliographies, historical comparison, prior-claim recognition, or references to research activity. These are useful evidence of visibility or attribution, but do not qualify as primary research impact without evidence of actual methodological or mathematical dependence.

**21 records.**

| ID | External author / project | Topic | Evidence / scope |
| --- | --- | --- | --- |
| [EXT-003](external-mentions/EXT-003.md) | teorth / Optimization Problems | Behrend leading constant | Historical bound and verification status in the Optimization Problems catalogue |
| [EXT-007](external-mentions/EXT-007.md) | lnv-louis | Gillibert fair traversal | Priority of public claim and corrected novelty scope, not proof dependence |
| [EXT-008](external-mentions/EXT-008.md) | JoshWright22 | Kourovka 20.51 | Research-activity reference only |
| [EXT-010](external-mentions/EXT-010.md) | BhavJain07 | Kourovka 20.51 | Prior-work audit reference |
| [EXT-036](external-mentions/EXT-036.md) | lnv-louis | Hamiltonian Cayley graphs, central Klein-four commutator | Novelty audit cites our folded lift; no proof dependence established |
| [EXT-038](external-mentions/EXT-038.md) | Svyable / unsolved-math-lab | Behrend formalization survey | Explicit historical reference to 555tery, Cairn C-58 and coefficient 2.665303 |
| [EXT-039](external-mentions/EXT-039.md) | pw / erdosproblemaday-verification | Behrend historical benchmark | External Kawane referee report lists our earlier coefficient; no mathematical dependence |
| [EXT-044](external-mentions/EXT-044.md) | vynet-ai / Vynet | Behrend historical chronology | Bibliography P6; C-58 identified as earliest public improvement of EHPS located by the team's bounded search |
| [EXT-045](external-mentions/EXT-045.md) | grow-qb | Behrend transverse two-interval construction | Notes CubeJerry's attribution of earlier work to 555tery; own proof dependence not established |
| [EXT-046](external-mentions/EXT-046.md) | M. A. Levashov | BMM 2023 ultimate tic-tac-toe note | 2024 journal bibliography and in-text use of rules; overlapping authorship, earlier research |
| [EXT-047](external-mentions/EXT-047.md) | Zachary J. Lewis / ZachL111 | Behrend signed-displacement construction | Four manuscripts cite our refined displacement; Lewis–Donahue follow-on chain, no demonstrated dependence on our specific proof |
| [EXT-048](external-mentions/EXT-048.md) | Ahraz Arifuddin / ahrazzle | Erdős 160 thin-shell coloring bound | Merged proof explicitly compares our proposed 3/4 exponent; independent block-energy derivation |
| [EXT-049](external-mentions/EXT-049.md) | ProofXiv / bay-operated AI novelty audit | Behrend benchmark; Erdős 128 | Historical comparison and explicit citation of issue #114 in research map, no proof dependence |
| [EXT-051](external-mentions/EXT-051.md) | I-Wei Tseng | Pääkkönen degree-discrepancy preprint | Version 3 cites three earlier public reports; Pääkkönen v5 cites Tseng v3, no further direct attribution |
| [EXT-052](external-mentions/EXT-052.md) | Thomas Bloom / Erdős Problems | Erdős 160 upper bound | Official problem-page Recent developments links our exact Palomar registration; missing logarithm in displayed formula |
| [EXT-057](external-mentions/EXT-057.md) | AccelerateHumanity / Open Math Swarm | Erdős 160 asymptotic upper bound | Explicit Pokulevskii and Palomar citation; separately proves a weaker known bound |
| [EXT-058](external-mentions/EXT-058.md) | Juan Beltran / Mandrilsquad1441 | Erdős 160 finite colourings | Credits M(8) ≥ 98; independently finds M(8) ≥ 102, M(9) ≥ 130 and M(10) ≥ 155 |
| [EXT-061](external-mentions/EXT-061.md) | luca-derosa-icarus / Left to Solve | Free biquandles in the historical weak category | Three public prior-work reviews/confirmations cite our earlier Hexagon theorem; adjudication pending |
| [EXT-064](external-mentions/EXT-064.md) | Liuning Peng / Magicalliuning | Weiss prime-order vertex-transitive graphs | Explicit earlier-result recognition, independent shorter proof and source-reported Lean formalization of the same theorem; no proven downstream dependency |
| [EXT-065](external-mentions/EXT-065.md) | Antonio Guastella / Whoneon | 21 equal disks in a disk | Historical literature-survey reference to our candidate; no independent audit or mathematical dependency |
| [EXT-067](external-mentions/EXT-067.md) | jason-aelf / Lean4Human | Weiss prime-order vertex-transitive graphs | Explicit reference to our separate prime-order family in unicyclic cone research; no proof dependence |

## 3. External reviews of our work — proof checks and computational replication

External verification, independent or alternative implementation, formal replay and scope review of our own results or proposals. A review is valuable corroboration but not evidence of downstream research use by itself. If a review also produces a genuinely new derived result using our work, document the dependency explicitly before promotion to section 1. Mixed records assigned by the strongest qualifying evidence; they are counted once.

**19 records.**

| ID | External author / project | Topic | Evidence / scope |
| --- | --- | --- | --- |
| [EXT-011](external-mentions/EXT-011.md) | sturdy4days (Kao repository) | Lauret–Linowitz Q4.10, cubic relative-trace rigidity | Independent AI-assisted proof review |
| [EXT-014](external-mentions/EXT-014.md) | GuillaumeBAUD-coder and wangjinyuan | Exact periods of OEIS A002067 modulo odd primes | Attribution and general proof review, no downstream use established |
| [EXT-017](external-mentions/EXT-017.md) | sturdy4days | OEIS A081556, infinite even exceptions | General proof check and shorter argument for same family |
| [EXT-021](external-mentions/EXT-021.md) | BrandonHilde | Optimal circle packings for n=21 and n=22 | Independent verification implementations; no subsequent result dependent on the proof established |
| [EXT-027](external-mentions/EXT-027.md) | sturdy4days | BCNW Q5.7 — extension closure and orbit depth | Independent AI-assisted proof review of both parts |
| [EXT-028](external-mentions/EXT-028.md) | sturdy4days | BCNW Q5.25 — local reductivity, orbit depth and reductivity | Independent AI-assisted checks of both constructions |
| [EXT-029](external-mentions/EXT-029.md) | sturdy4days | BNS Problem 5.21 — arbitrarily large rigid finite biquandles | General argument review and finite checks |
| [EXT-030](external-mentions/EXT-030.md) | sturdy4days | Darné — residual nilpotence of inner group versus quandle | Independent AI-assisted review and pinned Lean formalization of the counterexample |
| [EXT-031](external-mentions/EXT-031.md) | sturdy4days | Metabelian Burnside group M(2,16) | Independent computational reproduction and written check of the general argument |
| [EXT-032](external-mentions/EXT-032.md) | sturdy4days | Skew braces of nilpotent type — Conjecture 6.1 | Independent AI-assisted order-96 counterexample review |
| [EXT-033](external-mentions/EXT-033.md) | sturdy4days | Intersection of descending inner twisted commutator classes — Problem 2 | Independent AI-assisted reduced-product proof review |
| [EXT-034](external-mentions/EXT-034.md) | sturdy4days | Freeness of the associated quandle of a free biquandle | Independent AI-assisted universal-property proof review |
| [REV-012](external-mentions/REV-012.md) | sturdy4days and hermitokatt | FIKM 28A: strong versus weak target scope (review of our proposal) | Scope review of our proposal; not verification of full conjecture |
| [REV-014](external-mentions/REV-014.md) | drdedge and bigdegenenergy | Profinite quandle reconstruction, LTS PR #175376 | AI-assisted scope reviews; requests precise gluing data and nontrivial cross-actions, not proof audits |
| [REV-004](external-mentions/REV-004.md) | manolosake | Gaussian-channel quantum capacity near entanglement-breaking threshold | Independently reproduced our refined exponent and all 412 positive type balances; manuscript adoption not established |
| [EXT-040](external-mentions/EXT-040.md) | devin / Cairn Commons | Behrend bound C-58 | Positive AI-assisted statement-fidelity, upstream CI and exact comparison review |
| [EXT-041](external-mentions/EXT-041.md) | kvnloo / Kevin Rajan | Behrend bound C-58 | Positive AI-assisted proof audit and independent rational strip/density checks; no Lean replay |
| [EXT-053](external-mentions/EXT-053.md) | Cameron-Lyons | Alsinai–Ahmed Conjecture 4.1, Hamiltonian detour sets | Three AI-assisted external reviewers report no gaps in our December 1 proof and recognize it predates the merged Lean proof; dependence unestablished |
| [REV-015](external-mentions/REV-015.md) | MinMax Arena | Circle packing, n=21–23 | Official reports independently reproduce local contact solutions at all three radii; global proof reviews pending |

## 4. Acknowledgments of our contributions and reviews of others' work

Acknowledged candidate results, corrections, literature pointers, proposal revisions and related contributions. Includes actual corrections of external proposals when the evidence does not yet establish a subsequent mathematical investigation building on our result. A promise to incorporate or cite is not demonstrated reuse.

**21 records.**

| ID | External author / project | Topic | Evidence / scope |
| --- | --- | --- | --- |
| [EXT-012](external-mentions/EXT-012.md) | koolkao | Absolute-value variance inequality (MO 478393) | Two extensions credited in actual proposal diff; downstream mathematical use not established |
| [EXT-013](external-mentions/EXT-013.md) | koolkao | Chordal non-Hamiltonian graphs of toughness 3/2 (MO 504792) | Credited deduction and proposal withdrawal; not a new downstream research result |
| [EXT-016](external-mentions/EXT-016.md) | rpinho | Alsinai–Ahmed Conjecture 4.1 (detour different-distance sets) | Candidate proof cited in actual proposal diff; verification pending |
| [EXT-018](external-mentions/EXT-018.md) | devos50 | PeerSwap quantitative mixing estimates | Correction and quantitative example acknowledged |
| [EXT-019](external-mentions/EXT-019.md) | justinlyson | Kása's de Bruijn Hamiltonian packings | Alternative argument and literature review acknowledged |
| [EXT-020](external-mentions/EXT-020.md) | rpinho | Zhao–Ge Conjecture 4.1, antichain shadows | Candidate partial results acknowledged; incorporation pending |
| [REV-001](external-mentions/REV-001.md) | koolkao | Isospectral spherical space forms, PR #89918 | Review correction explicitly credited in merged problem catalogue |
| [REV-002](external-mentions/REV-002.md) | RainRat | Giuga numbers, PR #93810 | Acknowledgment of our review / correction |
| [REV-003](external-mentions/REV-003.md) | TimurAutomation | Hexagonal-grid identifying codes, PR #91055 | Acknowledgment of our review / correction |
| [REV-005](external-mentions/REV-005.md) | rpinho | DNA code, PR #153886 | Acknowledgment of our review / correction |
| [REV-006](external-mentions/REV-006.md) | sturdy4days | Fuglede in Z/180Z, PR #89513 | Acknowledgment of our review / correction |
| [REV-007](external-mentions/REV-007.md) | ultimatechris | Three cubes, statement PR #99850 | Acknowledgment of our review / correction |
| [REV-008](external-mentions/REV-008.md) | yotam1001 | Sun restricted sumsets, PR #104709 | Acknowledgment of our review / correction |
| [REV-009](external-mentions/REV-009.md) | yotam1001 | Sun A308656, PR #104747 | Acknowledgment of our review / correction |
| [REV-010](external-mentions/REV-010.md) | yotam1001 | Erdős–Lacampagne–Selfridge Conjecture 2, PR #104735 | Acknowledgment of our review / correction |
| [REV-011](external-mentions/REV-011.md) | yotam1001 | Erdős–Lacampagne–Selfridge Conjecture 1, PR #104723 | Acknowledgment of our review / correction |
| [EXT-037](external-mentions/EXT-037.md) | 1337isnot1337 / Cinna Davis | Alpöge Lean reading edition, rational abc | Source commentary credits our exposition of two proof steps; not a new mathematical result |
| [REV-013](external-mentions/REV-013.md) | daniel-munro / Leaps in Bounds | Circle-in-circle packings, n=21,22,23 | Catalogue maintainer response: closed without mathematical review; requires accepted literature or checkable certificate |
| [EXT-055](external-mentions/EXT-055.md) | Devin Wright / Cairn C-10 | Erdős minimum overlap | Author acknowledges independent witness review and withdraws unverified two-sided bracket |
| [EXT-060](external-mentions/EXT-060.md) | 1337isnot1337 / Cinna Davis | Random graph embeddings, face-count comparison | Public contributor ledger attributes our partial bridge-assembly argument; no downstream proof reuse established |
| [EXT-066](external-mentions/EXT-066.md) | 1337isnot1337 / Cinna Davis | Weak BSD Lean proof simplification | Three explicit merged integration PRs, contributor acknowledgment and 23 merged contributor PRs; no original-research dependency claim |

## Secondary reproductions and indexing

| ID | External project | Topic |
| --- | --- | --- |
| [SEC-001](external-mentions/SEC-001.md) | u00dxk2/bounds-ledger | Mirror of the Optimization Problems catalogue |
| [SEC-002](external-mentions/SEC-002.md) | GasStationManager/VibeRegistry | Palomar overlay registration metadata |
| [SEC-003](external-mentions/SEC-003.md) | aiXiv indexing and problem catalogue | Three articles indexed; BCNW Q5.7 / Q5.25 and FIKM Problems 10 / 28 linkage |
| [SEC-004](external-mentions/SEC-004.md) | ricfulop / MIT CBA GigaLean | Indexed Lean source and corpus archive |
| [SEC-005](external-mentions/SEC-005.md) | Delphi.science | Bibliographic indexing of Behrend (Palomar) and all four Hexagon preprints |
| [SEC-006](external-mentions/SEC-006.md) | arr-research / AIRR | Registry links our Erdős 128 certificate replay to two papers |
| [SEC-007](external-mentions/SEC-007.md) | tecunningham / ai-discovery-data | Uses historical Behrend bound as a data point in discovery-rate analysis |
| [SEC-008](external-mentions/SEC-008.md) | AI Proof Watch | Hexagon 2612.01373v1 citation and summary; Behrend Palomar screening status |
| [SEC-009](external-mentions/SEC-009.md) | Wolfram MathWorld | Quandle article attributes sharp additive depth bounds to Hexagon 2612.01373v1 (directly verified) |

| [SEC-010](external-mentions/SEC-010.md) | Gona79 / C1a certified bounds | Spanish-language archival inventory links the Behrend catalogue proposal and its 2.665303 bound |
| [SEC-011](external-mentions/SEC-011.md) | Palomar Registry | Registered Lean formalization of our Erdős #160 upper bound, PALOMAR-2026-12-18-000083 v1 |
| [SEC-012](external-mentions/SEC-012.md) | OpenAlex | Four Hexagon preprints indexed as separate Work records; no research reuse established |
| [SEC-013](external-mentions/SEC-013.md) | Semantic Scholar | Three Hexagon preprints (including prime plateau) indexed under the same author ID; no research reuse established |
| [SEC-014](external-mentions/SEC-014.md) | arXiv++ & Hexagonmath Combinatorics | Secondary catalogue entry for the Pokulevskii–Silva prime-plateau preprint |
| [SEC-015](external-mentions/SEC-015.md) | Nervous-Machine / DEBRIEF | Weekly automated triage lists our Palomar Erdős #160 formalization; not yet an audit |

| [SEC-016](external-mentions/SEC-016.md) | dsj1984 / What's Settled | Automated provenance indexing of Palomar Behrend and Erdős #160 registrations |
| [SEC-017](external-mentions/SEC-017.md) | weiyangzen / Awesome Theorems × X4S | Metadata indexing of BehrendCertificate.main_result; graph linkage qualified, no replay |

| [SEC-018](external-mentions/SEC-018.md) | Polik9000 / erdos-ai | Palomar-to-Erdős index records our #160 registration; no mathematical reuse established |

## Related projects — not confirmed citations

| ID | External project | Topic |
| --- | --- | --- |
| [REL-001](external-mentions/REL-001.md) | ElonSG / the-omega-institute | Orbit-series tree conjecture |
| [REL-002](external-mentions/REL-002.md) | Toolbloxindex | Orbit-series tree research |
| [REL-003](external-mentions/REL-003.md) | FlareZ123 | Orbit-series tree recognition |
| [REL-004](external-mentions/REL-004.md) | stgoa/collatz | Collatz merger research |

## Non-mathematical contributions

| ID | External project | Topic |
| --- | --- | --- |
| [TECH-001](external-mentions/TECH-001.md) | ai-forever/giga_agent | Merged settings-save notification fix |

## Maintenance and evidence logs

- [Maintenance protocol](external-mentions/MAINTENANCE.md)
- [Commit-level evidence](external-mentions/COMMIT_EVIDENCE.md)
- [Search-pass reports](external-mentions/search-passes/)

All 67 EXT IDs, 15 REV IDs, 18 SEC IDs, 4 REL IDs and 1 TECH ID retain their original evidence files and paths. The EXT and REV prefixes are historical identifiers, not category labels. The current section assignment controls classification. No records deleted, duplicated or renumbered.
