# PASS-059 — formal arithmetic follow-up and longer-progression descendant screening

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and excerpts of PASS-058, PASS-051, EXT-045, EXT-047, EXT-038; read EXT-004 in full before classification. Baseline 72 records, 14 research-use groups / 13 identifiers. Prioritize fresh changes in known research chains, exact descendant certificate fingerprints, and less-covered scholarly indexes. Repeated some author searches solely for fresh indexing, with new exclusion terms and catalogue domains.

## Public web and catalogues

Submitted fast queries:
- "Pokulevskii" "quandle" citation -site:github.com -site:hexagonmath.org -site:aixiv.online (7 days)
- "555tery" "Behrend" "proof" -site:github.com -site:teorth.github.io (7 days)
- "091d255a" Behrend -site:github.com
- "555tery" "Erdős" site:proofatlas.ai OR site:rstation.ai OR site:openproofnetwork.org
- "Pokulevskii" mathematics site:zenodo.org OR site:osf.io OR site:figshare.com
- "Pell-Number Filtrations" "reference" -site:hexagonmath.org -site:aixiv.online
- "Pokulevskii" "quandle" site:explore.openaire.eu OR site:datacite.org OR site:core.ac.uk
- "555tery" "erdos" site:airr.science OR site:proofatlas.ai OR site:openproofnetwork.org
- "Danil Pokulevskii" "citations" -site:github.com
- "Pokulevskii" "quandle" "réductivité" OR "reductividad" OR "Reduktivität"

Returned unrelated Pell-number entries (AI Proof Watch and DBLP), Eriksson's business/research site, Babel Bible concept index, and Hexagon group-theory subject listing including our own additive stabilization article. No new external attribution verified in these returned results. Direct opening of https://hexagonmath.org/2612.02511v1 and https://aixiv.online/search?q=Danil%20Pokulevskii failed. Domain-filtered queries do not constitute exhaustive direct searches of the databases.

## Repository change detection

Fetched main heads:
- grow-qb/open-math-agents ff016ddfc3ae2843c1b63b5b9dd93b99fc32920c (Nov 28, mo-445819).
- vynet-ai/erdos-142-lower-bound 8bbf4e1b22b171cdcaff902c5b16a23ad574ac8e (Nov 30, unchanged from EXT-045; formatting commit).
- tecunningham/ai-discovery-data c2235e44ed6375b461b601e33776360a4677edaf (Dec 8; timeline figures).
- Svyable/unsolved-math-lab 81d44abd787223954129f821d5806a031963a72a (Dec 16 13:28:17 UTC).
- ZachL111/erdos-142 29393e1f42d1cdb228e50ca50c3a28eb05492c03 (Dec 17 02:00:41 UTC).
- 0thernes/erdos-142-frontier-dossier 6c80767c0831aa3b48347e3eda83a9c0261ae8f3 (Dec 16 16:56:05 UTC).

Head metadata alone is not a full history or proof audit. For Svyable, inspected [new commit diff](https://github.com/Svyable/unsolved-math-lab/commit/81d44abd787223954129f821d5806a031963a72a) adding six attack specs for Erdős #1142, #313, #709, #710, #418, #694; no matching handle or mathematical connection to our results identified. Read [Behrend survey](https://github.com/Svyable/unsolved-math-lab/blob/81d44abd787223954129f821d5806a031963a72a/research/stack-codes-matrix/BEHREND-RAMSEY.md#L25-L30), blob 6e60751f8101f3482f9153dc5d1e9f74c05a8768; retains historical 555tery / C-58 reference, already EXT-038. No actual proof adoption demonstrated.

### Donahue: additional formal arithmetic (EXT-004)
- **Additional exact exponential-conversion formalization (PASS-059, checked 2026-12-17):** [BehrendIntegerTransfer.lean, lines 1569–1588](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6c80767c0831aa3b48347e3eda83a9c0261ae8f3/lab/behrend_integer_transfer/BehrendIntegerTransfer.lean#L1569-L1588), blob 6d5959fc4f86cab03b050a274d548d6d0122c693, expressly identifies the Pokulevskii ceiling and proves three integer inequalities at the fixed inputs q=10^12, p=784608022421, including 58050965873 < 58050965917 and (10^11)^q < 2^p * 58050965917^q, followed by the squared-coefficient comparison. The [manuscript, lines 80–86 and 102](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6c80767c0831aa3b48347e3eda83a9c0261ae8f3/lab/behrend_integer_transfer/paper.tex#L80-L86) (blob e2cdd659c97e84c70e261dea9c0a67ab107cf817) interprets this as the conditional numerical conversion of the previously documented modified-operator rate 0.58050965917 to C4c < 2.50536707478. The generic [Green–Wolf transfer, lines 1008–1013](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6c80767c0831aa3b48347e3eda83a9c0261ae8f3/lab/behrend_integer_transfer/BehrendIntegerTransfer.lean#L1008-L1013) requires IsDiscreteTorusPotential; the [earlier specific IntegerTransfer.lean](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6c80767c0831aa3b48347e3eda83a9c0261ae8f3/lab/tower_envelope_record/IntegerTransfer.lean#L650-L652) still defines DiscreteTowerRealization as a hypothesis. No concrete instantiation for the modified continuous operator was established by the inspected package. The [operator manuscript](https://github.com/0thernes/erdos-142-frontier-dossier/blob/6c80767c0831aa3b48347e3eda83a9c0261ae8f3/lab/tower_envelope_record/paper.tex#L64-L94) retains the prior geometry and reports the same bracket and conditional transfer already in EXT-004. These are additional formal arithmetic and attribution evidence, not a new improved coefficient, an independent author, or a full end-to-end verification of the optimized geometry. The dossier revision is dated 16 December 16:56:05 UTC; initial publication date of the additional transfer package not established. No local Lean replay.


Also directly read dossier README, cross-registry index, one-sided and two-sided tower README, integer transfer README, and operator README and TeX. They distinguish fixed-witness reuse from new operator optimization. The dossier README repeats the already known one-sided and strip-dependent same-witness results (EXT-022/004). The cross-registry index concerns the author's own presence and does not establish a new citation to our work. The initial guessed PalomarSolution.lean path in behrend_integer_transfer returned 404; the correct BehrendIntegerTransfer.lean was fetched using its README filename. Certificate.lean lines 898–909 confirm the rational comparison, not a theorem about unrestricted optimality.

### Lewis: new Tier-6 results, no established dependency on us

Read [Dec 17 commit diff](https://github.com/ZachL111/erdos-142/commit/29393e1f42d1cdb228e50ca50c3a28eb05492c03), [Tier-6 TeX](https://github.com/ZachL111/erdos-142/blob/29393e1f42d1cdb228e50ca50c3a28eb05492c03/tier-six-lifts/tier-six-lifts.tex) (blob 26188dedc272c55b610b2b64dc17bc65534c0345), [README](https://github.com/ZachL111/erdos-142/blob/29393e1f42d1cdb228e50ca50c3a28eb05492c03/tier-six-lifts/README.md) (blob 13c1f37e6d46d70f2c919d808a3d4d8ef2c7dbb5), and [TierSixLifts.lean](https://github.com/ZachL111/erdos-142/blob/29393e1f42d1cdb228e50ca50c3a28eb05492c03/tier-six-lifts/lean/TierSixLifts.lean) (blob f5a8e8ec5dab009df9a3042ee69adf1a88bebe87). Author Zachary J. Lewis, unrefereed, disclosed AI assistance. The paper claims improved lower-bound coefficients for k=33..64 with exponent 1/6, using periodic digit lifts, stage densities and terminal sparse sets, and compares against Donahue's Dec 16 tier-six benchmarks and O'Bryant. Examples C33<18.939776, C44<17.520059, C64<14.373336. Lean source imports Init and documents exact rational tests; no independent replay or world-record validation performed here. The cited works and formal checks do not establish use of our specific five-strip displacement or C-58 proof. Earlier EXT-047 is a direct named comparison in Lewis's signed-displacement work, not evidence that all subsequent papers inherit our mathematics. No new attribution group.

## Exact code fingerprints and public discussions

GitHub code search (cap 15):
- "58050965917" -user:0thernes -user:555tery: 2 returned unrelated numeric data paths (race CDF and trading strategy data); not separately read, no confirmed dependency.
- "fab9ee77e4d573e609a192df8a5cd163abf9485d6402b02735f5df3334ef2d58": 10 returned paths in Donahue's atlas/dossier, five each. This is the modified-operator witness SHA-256, not our original witness. No independent user in returned hits.
- "behrend_4c_record_exact_exponential" -user:0thernes: 0.
- "091d255a21a654eb91e83e3b72af43c7ea3cafca" -user:555tery -user:0thernes: 3 returned paths (srikant07-dev audit and two TeX sources), existing EXT-023, unchanged pinned revision fd8646d0daa2bb3eaebae37962378fd58ee59442; no new author.
- Local registry search "behrend_integer_transfer" repo:555tery/quandle-orbit-series: zero returned. Read EXT-004 directly to avoid relying on search completeness.

Fetched [atlas issue #6](https://github.com/0thernes/erdos-142-atlas/issues/6) timeline, 10 returned comments; no comment with creation date >= Dec 16 in returned data. No new external reply claimed. Search indexing and source access are incomplete.

## Outcome

EXT-004 supplemented with additional explicit comparison and exact conversion formalization, not a new numerical coefficient or independent mathematical-use group. No new confirmed citation group or reclassification. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limits: inaccessible direct Hexagon and aiXiv links, capped code search, selected repository histories, no independent Lean or numerical replay, no full end-to-end transfer audit. Public-web queries did not yield new independently attributed results; no exhaustive coverage claim.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
