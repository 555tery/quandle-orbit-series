# PASS-076 — Lewis–Donahue successor chain, merged Erdős 160 citation and recent GitHub discussions

Date: 2026-12-18 (local). Registry baseline: main 6d51a093f8b78b6a4b09cff0be9c8f8ad5183d31, PASS-075; 74 evidence groups, 14 research-use groups. Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md, PASS-075/072/051/042/048/059/056 and relevant EXT-001/004/009/022/025/026/035/042/043/047 files. Prioritize previously unexamined revisions and downstream proof provenance rather than repeating old names-only searches.

## New evidence

1. **EXT-048, new benchmark group.** Ahraz Arifuddin's [merged PR 2581](https://github.com/1337isnot1337/solved-conjectures/pull/2581), 18 December 07:45:12 UTC, and [merged mathematical text, line 11](https://github.com/1337isnot1337/solved-conjectures/blob/efb850ac97d80e895b3fca0b049ac4c741463e55/results/ruzsa-uniform-progressions/erdos-160/colouring.md#L11) explicitly recognize our proposed Erdős 160 bound with exponent 3/4 and log-log exponent 1/4. Checked full PR body, commit (adae79b6883d85937a5276e30714efa4ca8d2104), diff/file list, merged source blob c01bb3e0835018dd355e18dd2abf3b5475edcd98 and linked original 13 December comment. Arifuddin's new 13/14 block-energy argument relies on Davis and Shi–Dong instead; our stronger stated asymptotic remains a separate candidate, not a proof dependency. High attribution confidence, no local proof replay.
2. **EXT-047, three additional formal bibliography entries.** Read complete TeX for premarked-tower, slope-memory-tower and two-regime-tower at ZachL111/erdos-142 1d7940109b04259f76b624295722de8be02a2913; inspected path histories and exact bibliography/intro lines recorded in EXT-047. Reported C bounds 2.505332040, 2.505331897, 2.505331886, respectively. All acknowledge our prior refinement in the historical lineage, not demonstrably as a lemma or computational input. Same author and topic; not new groups.
3. **Second-/third-order chain.** At Donahue's erdos-142-behrend-4c-record-v3 d5b695867cf365f88a5de291e002a742bf8f0b40 directly read Retained.tex (blob 0993964b850fd1a43ab222ace2d8ac7be843d17f) and Joint.tex (24f226f05bbe30b45b41c570caf40ab621968a30). They explicitly build on Lewis's two-regime profile and prior estimates, giving conditional rates 0.58051852794 and 0.580518528000. The exact cited Lewis revision d747596743effbbdb96fe55858a8ac78c483f1c5 has identical source blob c680f3e040aa4818167c42f0b87b888a6f0a3fdc and our bibliography. Lewis's later tower-interpolation/main.tex (06106bb2c21b536d8bd77c870abd0354161234e3) explicitly uses these follow-on corrections separately, reports 0.580518528100, coefficient <2.505331884336507. This is strong evidence of actual inter-author mathematical reuse at those edges, not established transitive dependency on our specific refinement. Original Lewis paper explicitly excludes our numeric bounds as proof inputs. No replay.
4. **Other Lewis branches:** read five-terms/main.tex (7f2a630928812a67b427c18e35fe194109142831), tier-six-lifts/tier-six-lifts.tex (26188dedc272c55b610b2b64dc17bc65534c0345), conditional-columns/main.tex (659faac41f1f84943116da3807919f50a19c3bab). Five-term paper builds on Donahue's construction with narrower weighted sum: 6(log2(3/2))^(1/3) versus 6(log2(5/3))^(1/3). Directly read Donahue's FiveTerms.tex at erdos-142-atlas 58561c07aa30982ed1fe9545a3eb8e961358403e (blob 634e156675d7a553b679f11abb9a9eb07009749a), dated 12 December. Longer progressions use Rankin/lifts; conditional-columns exponent 10000/37109 uses separate interpolation/column estimates. No direct attribution to us or demonstrable proof reliance on our refinement in these branches. 
5. **Dashboard:** Donahue's new erdos142-battlespace-dashboard main 79d31c73134c53274d277fd1e3affb82ce23d9c4; direct README and HTML (10ab93c6afaa7a20aacd3c0fa954b84ff0f92db4). Behrend coefficient 2.665303, Palomar 000020, compared with RowMemory 2.505332611 (EXT-004); Roth 2/11 and Erdős 160 conditional target with draft PR #1 (EXT-025). HTML also names 555tery and igor9silva as mixed-vdW participants (line 675), no extra dependency evidenced. Source authorship and line locations in evidence records. Dashboard is same author's synthesis, not a new research group. Dossier and atlas heads 93ada7e2f0a01f9f6caaf2d5dfedfc6d0055539e and 42355ea85da57d30dc824d7ab43a1f59358b22b6, frontier head unchanged; not counted as new evidence merely for a new head.
6. **EXT-009:** [Cinna Davis direct response](https://github.com/1337isnot1337/collatz/issues/1#issuecomment-7832412326) on 18 December 06:31:57 UTC specifically acknowledges adjacent-pair reduction and COL-146a, keeping issue as reference; existing group, not new use by itself.
7. **Collatz independent line:** John-Colvin/By-The-Numbers main 8c349e616843f74b870e47aae99f85515c0e5155 (16 December 17:09:47 UTC), README and Results/40-JointRanks.lean (blob 0c99c4e95623c834f022b4a25a20548dd35bd63a), inspected. Ranks 9,3,2,1 for powers of the 36-state joint Syracuse mod 8/9 matrix; source lines 10–19 explicitly reference E.Y. Chang v7 arXiv 2603.11066v7 C.72/C.78, uniform lift, period-six tail factor 64/63 and denominator 252. No identified use of COL-161a; do not add merely for shared Collatz topic.

## Discovery queries and screening

Web search batches:
- "erdos142-battlespace-dashboard"
- "555tery" "M20" van der Waerden
- "prime plateau" "Pokulevskii" -site:github.com
- "Pokulevskii" "Erdős" after:2026-12-17
- "555tery" "2.505331"
- "555tery" "2.665303" after:2026-12-17
- "Pokulevskii" "conditional columns"
- "555tery" "2/11" "Roth" after:2026-12-17
- "Покулевский" "Эрдёш"
- "Pokulevskii" site:mathoverflow.net OR site:erdosproblems.com OR site:leanprover.zulipchat.com after:2026-12-17
- "Refined displacement bounds for the Behrend constant"
- "Pre-Marked" "Torus Towers" Lewis
- "Interpolation in the two-regime torus tower"
- "Ranks of the joint Syracuse transition"
- "Pokulevskii" site:zenodo.org OR site:openalex.org OR site:crossref.org after:2026-12-17
- "555tery" site:palomar-registry.org after:2026-12-17
- "Pokulevskii" site:hexagonmath.org/pdf -"Danil Pokulevskii"

Returned mostly our Hexagon catalogue, known Tao catalogue references and unrelated classical Behrend or quandle literature, no new independently verifiable attribution. Direct dashboard web retrieval failed; source HTML used instead. Erdős Problems direct access blocked by robots. No claim of comprehensive coverage of unindexed social or bibliographic content. Literature full-text/abstract search queries:
- "Danil Pokulevskii"
- "quandle-orbit-series"
- "Pell-Number Filtrations of Quandle Orbit Series"
- "Erdos142BlockCertificate"
- "555tery"
Returned related orbit-tree papers, BCNW, N-quandles literature, no new attributable citation. 

GitHub global code search:
- "Refined displacement bounds for the Behrend constant" -user:ZachL111 -user:555tery
- "erdos142-battlespace-dashboard" -user:0thernes
- "pokulevskii2026" -user:ZachL111 -user:0thernes -user:555tery
- "580518528100" -user:ZachL111 -user:0thernes
- "COL-161a" -user:555tery -user:John-Colvin
- "JointRanks" "Syracuse" -user:John-Colvin
All six final total_count=0 (COL-161a initially 429, successful retry zero). Indexing limitations apply. GitHub issue/PR search used:
- `"555tery" updated:>=2026-12-17 -user:555tery is:issue` and same with is:pull-request: 6 and 21 results. The filter does not exclude authored items reliably; screened for actual independent source.
- `"Refined displacement bounds for the Behrend constant" -user:555tery is:issue` and is:pull-request: zero. Initial mixed issue/PR queries rejected 422 and split accordingly.
- Directly read bodies and/or comments of solved-conjectures #2581, collatz #1, Left to Solve #142591 (existing EXT-014), #161126 (existing EXT-016), #116939 (existing Igor collaboration/EXT-001), optimizationproblems #511 (automated maintenance), alpoge-lean-deobfuscated #46 and #295 (translation/build coordination, not downstream use of original math). The Igor coauthored draft and its review are not new independent external mentions. Recent update timestamps alone did not establish new evidence. Other results included self-authored proposals, prior reviews and Meshery non-mathematical activity.

## Registry delta and limits

75 evidence groups (74 + 1 EXT-048), 13 citation/benchmark groups (12 + 1), research-use unchanged at 14 groups / 13 author-project identifiers. Reviews 16, acknowledgments 18, secondary 9, related 4, technical 1 unchanged. Updates to EXT-004/009/025/047 strengthen existing evidence; no duplicate group for distinct manuscripts by Lewis or Donahue's dashboard. No proof of a new direct downstream use in this pass, despite genuine Lewis–Donahue follow-ons. No end-to-end replay or independent certification of numerical results, no comprehensive coverage of search-restricted services. Follow-up: investigate the actual thin-shell or block-energy proofs for any specific shared dependencies; look for sources that use Lewis's geometric ancestry rather than only citing it, and resume Colvin/Chang provenance as new revisions appear. 
