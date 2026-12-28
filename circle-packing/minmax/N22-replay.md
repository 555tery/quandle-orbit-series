# N22 fresh replay instructions (submission companion)

These commands reproduce the original mathematical computational argument; they do not by themselves establish the validity of the mathematical pruning lemmas, and are not a Lean verification.

Download the original public [23,523,368-byte archive](https://github.com/user-attachments/files/35840056/n22_full_research.zip), plus the four pinned supplemental scripts:

- [replay_fixed.py](https://github.com/555tery/quandle-orbit-series/blob/5eb1828b7d7c7f9d8bdc231eafd2fc9b19efe298/circle-packing/certificates/n22/replay_fixed.py) (read-only comparison to archived output arrays);
- [verify_dense_tables.py](https://github.com/555tery/quandle-orbit-series/blob/a70f7c0787b85e1b9aef4d98b3782007d0854455/circle-packing/certificates/n22/verify_dense_tables.py);
- [verify_sparse_tables.py](https://github.com/555tery/quandle-orbit-series/blob/ba040996eb6ac3f652a6d8ac84690e21ffa28f65/circle-packing/certificates/n22/verify_sparse_tables.py);
- [verify_n22_algebraic_council.py](https://github.com/555tery/quandle-orbit-series/blob/328e697da368475210e5e6d839e739f5db8711ac/circle-packing/certificates/n22/verify_n22_algebraic_council.py) (256-bit fixed-point, original-radius intervals, positive determinants and no-zero endpoint check).

Use a fresh writable directory, preserve the original ZIPs (replays overwrite leaves and tables), Linux with Python 3, NumPy, Numba for the original triple driver imports, C++17/OpenMP, and no fast-math. The dated replay used Python 3.12.16, NumPy 2.3.5 and GCC 14.2.0; the triple run loaded only pure Python table definitions without Numba and used the original compiled C++.

## 1. Integrity and local checks

```sh
set -euo pipefail
unset PYTHONOPTIMIZE
printf '%s  %s\n' b7a2d4815ecad1ce65607cf11c91caff91222b41eeb3991a4520f89c67a48adc n22_full_research.zip | sha256sum -c -
unzip -t n22_full_research.zip
unzip -n n22_full_research.zip
sha256sum -c SHA256SUMS
unzip -n n22_cpp_continued_issue113.zip
unzip -n n22_triple_cpp_checkpoint_issue113.zip
unzip -n n22_cycle_certificate.zip
python -B verify_dense_tables.py n22_cpp
python -B verify_sparse_tables.py .
(cd n22_certificate && python -B verify_upper.py &&
 python -B lower.py --cover ../n22_triple_cpp/fixed_cover/cover_11405_8388608.leaves)
python -B verify_n22_algebraic.py n22_triple_cpp_checkpoint_issue113.zip
python -B verify_n22_algebraic_council.py n22_triple_cpp_checkpoint_issue113.zip
```

Dense pair entries: 2,791,044. Sparse pair entries: 195,457, counting the duplicate 2^20 copy. The final verifier checks the 50-digit root bracket at the same rational L,U as the separate lower/upper certificate.

## 2. Fresh triple-graph replay from all eight roots

```sh
cd n22_triple_cpp
g++ -O3 -std=c++17 -shared -fPIC triple.cpp -o triple.so
mv tables_22_5.4397189591_256.npz tables_22_5.4397189591_256.archived.npz
python -B driver.py --fresh --tag reviewer --m 4 5 6 7 8 9 10 11 --limit 20000000 --batches 1
python - <<'PY'
import json,numpy as np
R='5.4397189591'
a=np.load(f'tables_22_{R}_256.archived.npz');b=np.load(f'tables_22_{R}_256.npz')
assert set(a.files)==set(b.files)
assert all(np.array_equal(a[k],b[k]) for k in a.files)
expected=[6857,10825,31745,158731,1180879,4364955,8444693,9836443]
for m,count in zip(range(4,12),expected):
 z=np.load(f'reviewer_22_{R}_256_{m}.npz');stats=json.loads(str(z['history']))
 assert sum(x['nodes'] for x in stats)==count
 assert all(len(z[k])==0 for k in z.files if k.startswith(('frontier_','term_','deferred_')))
print('All eight profiles closed; 24,035,128 nodes.')
PY
cd ..
```

Do not mark incomplete triple checkpoints for m12,13 as exclusions.

## 3. Fresh fixed-composition and sparse replay

```sh
(cd n22_cpp && g++ -O3 -std=c++17 -fopenmp -shared -fPIC solver.cpp -o solver.so &&
 g++ -O3 -std=c++17 -shared -fPIC cover.cpp -o cover.so)
OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 python -B replay_fixed.py n22_cpp --full

# Keep every original leaves checksum before changing it.
(cd n22_cpp && sha256sum cover_11*.leaves > ../archived-first.sha)
(cd n22_triple_cpp/fixed_cover && sha256sum cover_11405_*.leaves > ../../archived-second.sha)
(cd n22_cpp
 for g in 2048 4096 8192; do python -B cover_run.py --id 11344 --grid "$g"; done
 for g in 2048 4096 8192 16384 32768 65536 131072 262144 524288 1048576; do
   python -B cover_run.py --id 11405 --grid "$g"
 done
 sha256sum -c ../archived-first.sha
 test ! -s cover_11344_8192.leaves
 test ! -s cover_11344_8192.pending
)
cmp n22_cpp/cover_11405_1048576.leaves n22_triple_cpp/fixed_cover/cover_11405_1048576.leaves
cmp n22_cpp/classes_22_13_9.npy n22_triple_cpp/fixed_cover/classes_22_13_9.npy
(cd n22_triple_cpp/fixed_cover
 g++ -O3 -std=c++17 -fopenmp -shared -fPIC solver.cpp -o solver.so
 g++ -O3 -std=c++17 -shared -fPIC cover.cpp -o cover.so
 for g in 2097152 4194304 8388608; do python -B cover_run.py --id 11405 --grid "$g"; done
 sha256sum -c ../../archived-second.sha
 test ! -s cover_11405_8388608.pending
)
python -B verify_dense_tables.py n22_cpp
python -B verify_sparse_tables.py .
```

The fixed harness explicitly reruns all archived base and fine class/budget/mode groups, not just resumes default progress files. Read the original README files for mathematical context. Refine the exact saved 2^20 leaf input, not merely its count. The final leaves SHA-256 must be 28e2d7b4bd959c05e66fa8e65df8154003e23054f3c60bb052e02625b7b402e6 (1,072,189 boxes). Every pending file for the replayed paths must be empty; the first excluded class ends with an empty cover. Verify the seed counts in each JSON match its preceding leaf count. Each split/transfer is exact; no box with a remaining unexplored frontier counts as excluded.

The original archive remains immutable; the replays here operate on extracted copies. A failure, timeout, missing input, or nonzero frontier is not a proof result. The independent clean-room reconstruction of the full original geometry/kernel remains an external-review task.
