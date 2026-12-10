# Improved Behrend-type constant for three-term arithmetic progressions

**Result (computer-assisted, awaiting external review).** Write r_3(N) for the largest cardinality of a subset of {1,...,N} containing no nonconstant three-term arithmetic progression. In the base-two normalization of [Tao's constant 4c](https://teorth.github.io/optimizationproblems/constants/4c.html),

$$\limsup_{N\to\infty}\frac{\log_2(N/r_3(N))}{\sqrt{\log_2 N}}\le 2\sqrt{2\log_2(10^8/58050963)} < 2.5053671906.$$

In particular the strict decimal coefficient 2.5053671906 is valid for all sufficiently large N. The threshold is not quantified. We do not claim an independently verified world record or a Lean formalization.

**Source and credit:** 555tery (research repository), with substantial ChatGPT assistance in parameter search, proof development, code and checking. The underlying reflection-doubling state tower, operator architecture and height argument are Deldor14's; our contribution is the rational parameter/displacement refinement and its certificate, with an explicit two-state analytic extension and a self-contained probabilistic integer transfer. See [ATTRIBUTION.md](ATTRIBUTION.md). Human review by the submitter and independent external review have not yet been documented.

## Reproduce from source

On a little-endian 64-bit Linux platform with Python 3.9+ and GCC supporting signed 128-bit integers and UBSan, run from this directory:

```sh
sh reproduce.sh
```

No external packages, floating-point optimization, downloaded witness or private conversation are needed. The generator starts with an integer constant vector and uses exact inward-rounded integrals and integer normalization. It writes the 33,817,608-byte witness, which a separate checker reads and verifies. Expected SHA-256:
`e71f02c4b5ca851cae7b874908db8380e8381edb8b72bf0f473b2bff0af0d6b2`.
The binary is intentionally generated from source rather than committed; the hash is pinned in SHA256SUMS. The proof does not assume convergence of the generation algorithm: only successful finite verification is used. No Python -O. The printed floating-point parameter diagnostics are display only.

Expected result: 4,227,201 node inequalities, zero failures, interpolation allowance 20, minimum integer margin 4. See [verification.log](verification.log). The exact log comparison is separate.

## Materials

- [PROOF.md](PROOF.md): complete mathematical argument, including the continuous operator, finite certificate, torus geometry and integer transfer.
- [parameters.py](parameters.py): rational domain and curvature checks; exact endpoint data.
- [generate_exact.cpp](generate_exact.cpp): deterministic integer witness construction.
- [replay.cpp](replay.cpp): separate integer checker.
- [log_bound.py](log_bound.py): rational proof of the rounded-up decimal bound.
- [verification.log](verification.log): local run of the exact generator and checker with UBSan, dated 2026-12-10.
- [CATALOGUE.md](CATALOGUE.md): proposed catalogue entry, not a submitted PR.

Research history: [step 61](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7559397892) (2026-12-09); [step 65](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7585453216) (analytic proof); [step 66](https://github.com/555tery/quandle-orbit-series/issues/78#issuecomment-7585624114) (previous independently reconstructed witness). The current all-integer generator produces a different valid witness, avoiding dependency on the previous binary or floating-point iteration.
