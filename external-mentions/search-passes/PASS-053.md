# PASS-053 — problem catalogue linkage, precise Erdős 160 attribution and downstream exclusions

Date: 2026-12-17 (local date). Type: Search.

## Preparation

Read EXTERNAL_MENTIONS.md, MAINTENANCE.md, SEARCH_LOG.md and relevant excerpts from PASS-052, PASS-049, PASS-028, PASS-044, PASS-040. Read SEC-003, SEC-005, SEC-006, EXT-001, EXT-025, EXT-026, EXT-036, EXT-007. Baseline 72 records, 14 primary research-use groups / 13 external identifiers. New focus: problem-level index linkage, fully qualified publication identifiers, exact external bibliography keys, downstream graph and Collatz fingerprints. The recent search window is refreshed to test for newly indexed material, not counted as new attribution solely because a result reappears.

## Public web and catalogue checks

Queries submitted:
- "Pokulevskii" mathematics citation December 2026 -site:github.com (7 days)
- "555tery" "quandle" site:gitlab.com OR site:huggingface.co OR site:codeberg.org
- "quandle-orbit-series" site:zenodo.org OR site:osf.io OR site:figshare.com OR site:archive.org
- "Pell-Number Filtrations" "quandle" citation
- "Pokulevskii" "quandle" site:mathnet.ru OR site:hal.science OR site:researchgate.net OR site:semanticscholar.org
- "Pokulevskii" "Hunter" "160" OR "Roth" December 2026
- "Biquandles and switch algebras" "Pokulevskii"
- "2612.02511" -site:hexagonmath.org
- "2612.02112" "quandle" -site:hexagonmath.org
- "prime plateau" "Silva" "Pokulevskii"
- "normal closure towers" "Dugongue" "quandle" -site:github.com
- "Bonatto–Crans–Nasybullov–Whitney Question 5.25" "Pell" site:aixiv.online
- "555tery" "erdos" -site:github.com -site:teorth.github.io -site:delphi.science (7 days)
- "Pokulevskii" OR "Pokulevsky" "quandle" -site:github.com -site:hexagonmath.org -site:aixiv.online (30 days)
- "Biquandles and switch algebras" site:aixiv.online OR site:zenodo.org
- "Pokulevskii" "quandle" site:mathoverflow.net OR site:mathstodon.xyz OR site:bsky.app OR site:reddit.com
- "Erdős" "160" "Zachary Hunter" Roth colouring lower bound
- "14596" "Collatz" "lean_assurance_lab"
- "555tery" site:airr.science
- "555tery" site:ccchallenge.org OR site:collatz-lab.org OR site:proofatlas.ai

### SEC-003 — BCNW Q5.25
- **Additional problem linkage, first observed 2026-12-17, PASS-053:** The indexed text of the [BCNW Question 5.25 problem page](https://aixiv.online/problems/bonatto-crans-nasybullov-whitney-question-5-25) now lists the same aiXiv:2612.05045 paper under two result records, both dated 2026-12-14: the negative answers to the two boundedness questions, and the explicit Pell-number depth formula for the matrix construction, alongside the finite-label depth formula. Its status is claimed disproved, with no independent check recorded on aiXiv. Two search engines returned the page text; direct opening failed. The date of creation of the problem linkage itself is unknown. This supplements SEC-003, not a second paper, independent review, or new record group.


Existing Hexagon additive stabilization metadata and aiXiv paper records reappeared. [Hexagon December list, page 11](https://hexagonmath.org/list/2612?page=11) identifies our Biquandles and switch algebras preprint at hexagon:2612.02511v1. Direct opening of that paper page failed. The identical arXiv number 2612.02511 is an unrelated physics paper by Tazimi; SciRate, Pith and SciXplorer results are false identifier matches, not indexing or citation of our work. The Pell paper's Hexagon ID is 2612.02112, distinct from aiXiv:2612.05045. Codeberg robots blocked. Domain-filtered queries do not establish exhaustive database coverage.

## Formal source and bibliography fingerprint checks

GitHub code searches (cap 25): "2612.02511" "biquandle" (2, own earlier reports); "2612.02112" "quandle" (2, own); "bonatto-crans-nasybullov-whitney-question-5-25" (0); "Pell-Number Filtrations" -user:555tery (0); "Palomar555tery2026" -user:555tery (6, known Donahue files); "OrdemDaEsperaNosPrimos" -user:igor9silva -user:555tery (0). The latter is the exact prime plateau Lean filename from EXT-001, and does not establish absence in unindexed repositories.

### EXT-025 — exact manuscript citation and transfer provenance
- **Exact in-text citation scope, PASS-053, checked 2026-12-17:** [Donahue, Sharp Quadruple-Sphere Direct 4-AP-Free Sets, Explicit Deterministic Sub-3/5 Upper Bounds for Erdős Problem #160, and the All-Prime Cubic-Norm ABBA Obstruction in Zero-Mathlib Lean 4](https://github.com/0thernes/erdos142-erdos160-upper-direct4ap/blob/1330c4c7952cf0501808457492aa514f5d0b4e10/paper/main.tex#L204), dated 15 December, explicitly cites the draft PR #1 for both the lower and upper estimates, and contrasts them with its own all-N deterministic bound k^5 <= 59049 N^3 (tower exponent log 9/log 41). The cited displayed lower bound in that manuscript omits the log-log factor in the original draft's Roth-derived estimate; it is a third-party benchmark statement, not an upgrade or validation of our theorem. The upper estimate exp(C (log N)^(3/4) (log log N)^(1/4)) is accurately identifiable. The same manuscript also cites our PR at line 54 and lists the [bibliography item at lines 45–50](https://github.com/0thernes/erdos142-erdos160-upper-direct4ap/blob/1330c4c7952cf0501808457492aa514f5d0b4e10/paper/refs.bib#L45-L50). Source blob 316937827ae2a63cf6f9ab5aa28f952aeb2e0c71 is unchanged from 6571068, so this is finer source-level localization, not a new paper or numerical record. No proof dependence established. The Roth-to-160 lower-bound observation is credited to Zachary Hunter in [Formal Conjectures, lines 79–89](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/160.lean#L79-L89), blob 526875ba677abc61ddf512dcdce4627df2d5bd07. Do not attribute that general transfer to our project; applying it to independently derived stronger Roth estimates alone does not constitute use of our results.


Fetched both manuscript revisions and verified identical source blob. Direct MathOverflow question 410808 opening failed; the attribution was confirmed in the actual Google DeepMind source and corroborated by the QEDmarket source mirror and Thesis problem page. This is a scope clarification, not a claim that the formal-conjectures file proves Hunter's result (the cited theorem is a statement with sorry). Prior PASS-052 correctly excluded Çıracıoğlu's independent Roth estimates; the transfer is not ours.

## Graph-theory and Collatz second-order candidates

Additional code queries (cap 25): "folded lift" "Cayley" -user:555tery (2); "pgroups.tex" "Gillibert" -user:lnv-louis (1, own); "14596" "Collatz" "defect" (25, capped); "github-555tery-quandle-orbit-series-114" -user:555tery (1, known AIRR registry); "PALOMAR-2026-12-13-000020" -user:555tery (4, known VibeRegistry, Tao catalogue and Donahue sources).

- Read [lnv-louis cayley-v4 novelty audit](https://github.com/lnv-louis/math/blob/a15b166ca0cf1d2ba31266249f1f0d635f478832/programs/cayley-v4/NOVELTY.md) and [proof](https://github.com/lnv-louis/math/blob/a15b166ca0cf1d2ba31266249f1f0d635f478832/programs/cayley-v4/PROOF.md). The former retains the EXT-036 citation of our folded-lift criterion and explicitly separates it from the author's central Klein-four theorem; the latter still contains no matching named attribution or folded-lift reference. The theorem claims Hamiltonicity for finite groups with central commutator subgroup V4. No new dependency or proof audit.
- Read [Omega Institute rational orthogonal gates appendix](https://github.com/the-omega-institute/trureturing-books/blob/c12a4b0302ebbfcc81a5fe614fee0136d0366c84/books/omega-unification/en/appendix-a-rational-orthogonal-gates.md), line 445. Its phrase "folded lift" concerns spinor trajectories and Hopf-line measurements, not Hamiltonian Cayley-graph lift criteria. False positive. An initial mistyped revision failed; corrected exact returned revision succeeded.
- Read [bruscaj/open-collatz current-work.md](https://github.com/bruscaj/open-collatz/blob/ce745da445e0d4adc62039e0aa9477c1e8cae749/library/literature/current-work.md#L395). The number 14596 there counts incoming odd departures in a different problem, from [lean_assurance_lab rStation paper 334](https://rstation.ai/problems/collatz/papers/334), dated 11 December. Our EXT-026 uses 14596 as the multiplicative upper bound on the positive defect decomposition arguments, reported 12 December. The different meaning, earlier date and absence of matching attribution rule out treating this numeric collision as citation. The actual rStation indexed abstract corroborates the odd-departure budget. No proof replay. [fumiki-t phase25_theory.json](https://github.com/fumiki-t/Collatz-conjecture/blob/08133017d4594e803af6a13cb10f92dc438b4b78/artifacts/phase25_theory.json) concerns distinct critical-cycle defect estimates and rational interval certificates; no matching 14596 or author attribution in this file. No full repository audit.
- Recent GitHub issue queries '"555tery" -author:555tery -user:555tery updated:>=2026-12-17', '"Pokulevskii" -author:555tery -user:555tery updated:>=2026-12-17', '"quandle-orbit-series" -author:555tery -user:555tery updated:>=2026-12-17' returned no hits. Date-qualified index search is incomplete; no claim that no new discussions exist.

## Outcome

Supplementary problem linkage for SEC-003 and manuscript-level scope clarification for EXT-025. No newly established independent mathematical use, citation group or reclassification. Counts unchanged: 14 research-use groups / 13 identifiers, 12 citations, 16 reviews, 18 acknowledgments, 7 secondary, 4 related, 1 technical = 72. Limits: direct aiXiv Q5.25, Hexagon new-paper and MathOverflow page unavailable, Codeberg robots, search caps and incomplete indexing, no independent Lean or numerical replay. Publication dates are not dates of discovery or index creation.

[Back to search-pass index](../SEARCH_LOG.md) · [External mentions index](../../EXTERNAL_MENTIONS.md)
