# Reproducible small-case checks

The two scripts are copied unchanged from the research repository at commit
`cc93a371137a41654a0728a4d2c6e7aa4110ceb1`, directory
[`question-5-25/hexagon/checks`](https://github.com/555tery/quandle-orbit-series/tree/cc93a371137a41654a0728a4d2c6e7aa4110ceb1/question-5-25/hexagon/checks).

Run from this directory using Python 3.10+ and NumPy:

```sh
python -m pip install numpy
python check_orbits.py
python check_retractions.py
```

The orbit check constructs the initial marked classes by traversing conjugation orbits of explicit matrix generators, and traverses each subsequent principal orbit using the previous term as generators. For the full model the elementary matrices with monomial coefficients, including the diagonal elementary units, generate the congruence group by increasing-degree elimination. All are involutions. The predicted parameter set is used only for comparison, not for orbit generation. The truncated cases impose all degree-two monomials equal to zero. The NTT checks use the three types of generators and the marked matrix. The retraction check constructs the entire finite operation table and repeatedly identifies equal rows, checking the quotient operation is well-defined.

Expected orbit output:
```
1 False full [16, 1]
1 False NTT [2, 1]
2 True full [256, 1]
2 False full [4096, 8, 1]
2 False NTT [8, 1]
3 True full [4096, 1]
3 False NTT [128, 2, 1]
```

Expected retraction output:
```
2 2 [4, 2, 1]
2 3 [12, 8, 3, 1]
2 4 [32, 24, 12, 4, 1]
2 5 [80, 64, 40, 16, 5, 1]
3 2 [6, 2, 1]
3 3 [27, 15, 3, 1]
3 4 [108, 72, 24, 4, 1]
3 5 [405, 297, 153, 33, 5, 1]
5 2 [10, 2, 1]
5 3 [75, 35, 3, 1]
```

These finite computations do not prove the general symbolic theorems. The manuscript's submission ZIP includes these scripts as supplementary material. They are not needed for LaTeX compilation.
