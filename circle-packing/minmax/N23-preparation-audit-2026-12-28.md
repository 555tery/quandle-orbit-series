# N23 submission-preparation audit — 28 December 2026

This snapshot records the fresh checks performed while preparing the MinMax P02 n=23 proof candidate for review. The full historical original-source replay is documented in the verified public archive's AUDIT.md; the additional fresh replay is not yet complete at the time of this snapshot. No independent external review or formal verification is claimed.

## Public archive availability and identity

All eight independent historical ZIPs at [the attachment comment](https://github.com/lefttosolve2/open-math-agents/pull/185910#issuecomment-7412317433) were downloaded, CRC-tested and hashed. They contain distinct file sets, not raw parts of the monolithic ZIP. The [reconstruction/checker](https://github.com/555tery/quandle-orbit-series/blob/74221b40f77c565f8f64412a33bf205de4441847/circle-packing/certificates/n23/verify_unpack_n23.py) freshly verified all eight part lengths and SHA-256 hashes, extracted 1,119 distinct files (250,194,702 bytes) and checked the complete 1,118-entry internal SHA256SUMS. That manifest itself hashes to e44994f74b942b9c1b8050e062bc523fe57c36e7e474f7354567761e8ff030aa. No byte identity of the prior monolithic ZIP is asserted. Exact original file manifest is complete, not merely CRC.

## Fresh results

The replay used Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1, llvmlite 0.47.0, GCC 14.2.0. The original data and 1,118-file manifest remained untouched; a working copy replaced only the historical /mnt/data prefix in 22 source/shell files.

- Original exact local checker passed: the enclosing radius root bracket has width 2e-90, exact square quadratic system and rational contraction; all 220 inactive pair and 10 inactive wall inequalities positive. 33 disk pair and 13 wall contacts. Local inverse-row margins verified. The original large local-ball extension checker also passed at radius 7/200. The root bracket's outward reciprocal endpoints were independently calculated using rational arithmetic. The current [P02 n23](https://minmaxarena.com/en/problems/circle-circle-packing/p02-n23-v1) joegun rational radius sits inside that bracket.
- Exact regeneration and comparisons passed on all three coarse grids 128, 256 and 512, with Oler core cap 18 and wall cap 14.
- Full m13 provenance DAG recomputed from archive: 324 files, 183 nonempty leaf batches, 2,467,169 terminal boxes. All group and hull count comparisons, exact intersections, group partitions, complete root-to-refinement transfers, final shard partitions and empty final frontiers passed in four separate original checks. These checks are arithmetic and coverage checks on supplied arrays; they do not themselves rerun the search that generated them.
- The fresh C++ root replay has already passed profiles 5, 6, 7, 8, matching every relevant output array and visit counts (207,933; 573,369; 1,269,645; 3,001,387), and remaining profiles/batches are underway. The original archive records the complete 123,501,444-visit same-source replay.
- All six round-9 exact-dual replay jobs now passed (24,520 records). Main words 0/1/2: 4,680, 1,221, 4,315 visits; word 0 intermediate pending 67, words 1/2 zero. Final shards 0/1/2: 1,990, 5,186, 7,128 visits; all zero final pending. 978 exact lower-radius localizations, all logged nonnegative-multiplier, support, stress and secant arithmetic repeated. No new numerical LP solve. Earlier affine stage and full C++ fresh jobs are still underway.

## Submission

The [fresh full replay guide](https://github.com/555tery/quandle-orbit-series/blob/f8c20fca2e5afb76a3505ec4e8398a10af4b9421/circle-packing/minmax/N23-replay.md) fixes the former ambiguity about reconstructing the eight ZIP parts and links a tested unpack verifier. The root system is exactly the 45-variable quadratic system named in the public archive. All 10 profiles and 10 final count words are closed in the **historical verified-manifest** same-source replay. The original publication's mathematical and arithmetic assumptions still require independent scrutiny. We recommend a separate six-reviewer council before sending the draft to MinMax.

