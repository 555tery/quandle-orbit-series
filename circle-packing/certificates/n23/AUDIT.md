# Reproduction audit (author/AI-assisted, 2026-12-04)

The global computational chain is closed. These are completed replays, not estimates. The replays use the same mathematical inequality generators and C++ source; they do not constitute an independent implementation, formal verification or external peer review.

| Stage | Replay scope | Result |
|---|---|---|
| Exact root and all inactive constraints | rational contraction and interval feasibility | PASS, root bracket width 2e-90 |
| Local inverse-row extension | rational inequalities at radius 7/200 | PASS |
| Certified angular tables | grids 128, 256, 512; initial cap inequalities | PASS |
| All ten root searches | 86,816,717 visits, reproduced from original roots, all stored arrays | PASS |
| All 326 C++ continuation/refinement batches | 36,684,727 visits, exact output comparison | PASS |
| m13 provenance | 324 nodes of file DAG, 183 nonempty terminal batches, 2,467,169 boxes | PASS |
| Composition grouping and hull/support transfers | all source words, arrays, exact intersections and partitions | PASS |
| Round 6 affine certificates | 30 hull rows, 1,694 group tests, 6,610 adaptive tests | PASS |
| Round 7 | all 9,200 adaptive records plus used secant probe decisions | PASS |
| Round 8 | all 4,149 records | PASS |
| Round 9 | all 24,520 records, 978 radius certificates, final empty frontiers | PASS |

Total C++ visits in the replay: **123,501,444**. The final round starts with 286 branches, adds 8,842 via splitting, and closes 7,364 by exclusion, 786 by empty support and 978 by radius certificates; no branch remains. All ten normalized profiles and all ten ordered words in the full remaining 13+10 cover are closed. The finite computation supplies a global lower bound under the stated geometric reductions and implementation correctness. The proof also uses published smaller-packing lower bounds and Oler's inequality; these external mathematical dependencies were not re-proved here. A source-level independent audit of every inequality generator, exact arithmetic/overflow assumption and the correspondence between code and the mathematical specification remains desirable before an unqualified public theorem claim. No external verification for n=23 or literature priority is asserted.

Logs: `prior_audit/` and `verify_main*.log`, `verify_shard*.log`. In the first attempt at refinement worker 1 the process hit a memory limit after four completed batches; the remaining 159 batches were replayed using per-output comparisons. The sum of the two completed worker logs and four initial records is 326 batches. Old README files retain historical status and may describe incomplete stages; they are included for provenance, not as the current conclusion.
