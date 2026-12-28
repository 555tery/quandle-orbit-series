# N23 public archive and replay guide

Use this guide rather than relying on the original monolithic ZIP filename. The archive [original attachment comment](https://github.com/lefttosolve2/open-math-agents/pull/185910#issuecomment-7412317433) gives eight **independent ZIPs**; they are not raw byte splits and must not be concatenated.

| Part | Original public download | Bytes | SHA-256 observed 28 Dec 2026 |
|---:|---|---:|---|
| 1 | [N23_proof_part_01_of_08.zip](https://github.com/user-attachments/files/35871499/N23_proof_part_01_of_08.zip) | 17670891 | `5d2c21c4d3c42334d53720e558ad0693183a28ca2ef2b67ab355355f6c862c1c` |
| 2 | [N23_proof_part_02_of_08.zip](https://github.com/user-attachments/files/35871494/N23_proof_part_02_of_08.zip) | 17542289 | `be24e2b82c1c6cbd01390e451e60b2e60b0e2180993e1cb5b468dce348df4347` |
| 3 | [N23_proof_part_03_of_08.zip](https://github.com/user-attachments/files/35871498/N23_proof_part_03_of_08.zip) | 17472693 | `97afcb47ec7aa09591ea3359c79391e6cf03c0dc1e3fb78503ac2d9ae8a8962e` |
| 4 | [N23_proof_part_04_of_08.zip](https://github.com/user-attachments/files/35871497/N23_proof_part_04_of_08.zip) | 17544977 | `5b3b148e71c850a59fef104b479a8010c03ab3aa7c95d3ed0f3656527960cc2a` |
| 5 | [N23_proof_part_05_of_08.zip](https://github.com/user-attachments/files/35871493/N23_proof_part_05_of_08.zip) | 17421134 | `0063d6cf29ca8c2359407947557f9435010f67d0b431bc58c83d827bc601faab` |
| 6 | [N23_proof_part_06_of_08.zip](https://github.com/user-attachments/files/35871495/N23_proof_part_06_of_08.zip) | 17468006 | `8df9853bbb6c03d20a1072d874b46c512d334fd91e1acaef7b0fbc30424d4c37` |
| 7 | [N23_proof_part_07_of_08.zip](https://github.com/user-attachments/files/35871492/N23_proof_part_07_of_08.zip) | 17540208 | `c354448da5c774f172480c271d75d307c0eb44ae0e9963e51f935456844f3f92` |
| 8 | [N23_proof_part_08_of_08.zip](https://github.com/user-attachments/files/35871496/N23_proof_part_08_of_08.zip) | 17598055 | `ed25bed1821cb979301d1ac0bdc4b456c3b2fdb4bb0da5b51d4860c63cbc531a` |

Combined compressed size: 140,258,253 bytes. Each ZIP passed CRC. There are 1,119 distinct files (250,194,702 unpacked bytes); every one of the 1,118 entries in the original manifest matches, and the one remaining file is SHA256SUMS itself (SHA256 e44994f74b942b9c1b8050e062bc523fe57c36e7e474f7354567761e8ff030aa). The **tree** has been verified against its included manifest; no claim that these independently compressed ZIPs reproduce the original monolithic ZIP byte-for-byte.

## Unpack and verify

Place all eight files in a directory `parts`, and download [verify_unpack_n23.py](https://github.com/555tery/quandle-orbit-series/blob/74221b40f77c565f8f64412a33bf205de4441847/circle-packing/certificates/n23/verify_unpack_n23.py) separately. The script checks exact sizes and hashes of each ZIP, all CRCs, rejects path traversal/symlinks and conflicting duplicate path content, extracts 1,119 files into a new directory, then verifies exact manifest coverage.

```sh
python -B verify_unpack_n23.py parts n23-review
(cd n23-review && sha256sum -c SHA256SUMS)
```

The original README, PROOF.md, AUDIT.md and all historical source files are in that tree. Keep the untouched extraction; work on a new copy.

## Quick exact local check (independent implementation)

The council's [standard-library verifier](https://github.com/555tery/quandle-orbit-series/blob/d40c53db223f35153786ac8342caa12239fe36f6/circle-packing/certificates/n23/verify_n23_root_independent.py) reconstructs the quadratic forms independently, verifies the exact 90-digit root interval and reciprocal endpoints, all inactive constraints and the weighted Neumann bound on radius 7/200. It needs only the frozen `n23_focus/portable/local23_data.json` from part 04 (hash checked inside script), not the full global archive. After downloading verified part 04 and this script, extract that one file and run `python3 -B verify_n23_root_independent.py n23_focus/portable/local23_data.json`. This is a local check, not a proof of global coverage.

## Full replay

The archived shell script uses /mnt/data; mount or copy the tree into that path in an isolated Linux environment, rather than overriding the original archive. Install the pinned requirements (Python 3; NumPy 2.3.5, SciPy 1.17.0, Numba 0.65.1, compatible llvmlite; C++17). Use assertions enabled (no `python -O` or fast-math). The current preparation used Python 3.12.16, GCC 14.2.0 and llvmlite 0.47.0. For a separate writable directory, first check the original manifest in the untouched tree. Then change only the literal /mnt/data prefix in the .py and .sh files of a verified *copy*; this does not change mathematics, data or original ZIP files. Original code hashes should be checked before path substitution, not afterwards. Install dependencies in an isolated Python environment (e.g., a venv).

```sh
cd /mnt/data
sha256sum -c SHA256SUMS
python -m pip install -r n23_round9/requirements.txt
bash n23_round9/replay_all.sh
```

The historical wrapper was assembled from individually successful jobs. For independently repeated stages, compare outputs to the original logs in `n23_round9/prior_audit/`, `verify_main*.log` and `verify_shard*.log`. The global C++ part can be memory-intensive; avoid treating a timeout or partial run as an exclusion, and use the `replay_root.py` per-profile and `replay_refinements.py` worker index/count options if needed.

Expected results:

- `verify_local23.py`: exact feasible algebraic root in the width-2e-90 interval; all 220 inactive disk pairs and 10 inactive wall inequalities strict.
- `extend_local035.py`: uniform local inverse-row sign in ball radius 7/200.
- `verify_tables.py`: exact grids 128, 256, 512; core cap 18, wall cap 14.
- `replay_root.py`: 86,816,717 total root visits, all output arrays matched; unresolved terminal/continuation data must be taken into the next stages, not treated as proof at this point.
- `replay_refinements.py`: 326 batches, 36,684,727 visits, exact output comparison. Combined 123,501,444 visits.
- `verify_coverage.py`, `verify_grouping.py`, `verify_partitions.py`, `verify_transitions.py`: complete 324-file m13 provenance DAG, 183 nonempty leaf batches, 2,467,169 necessary boxes, exact source/intersection/shard accounting.
- Exact `verify_prior6.py`, `verify7.py`, `verify8.py --full`, `verify9.py --full`: verify stored dual multipliers, affine bounds, branch partitions, support intersections, stress checks and secant certificates. In round 9: 24,520 nodes, 978 lower-radius localizations; all final frontiers empty. One intermediate pass leaves 67 nodes, which partition into the three final shards; do not confuse that with unresolved final nodes.

The mathematical proof still depends on the soundness of geometric projection/lift, all pruning inequalities and exact arithmetic/coverage. This is same-source replay with exact arithmetic, not a claim of independent mathematical verification or Lean proof.
