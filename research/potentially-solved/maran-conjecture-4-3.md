# Maran–Reddy–Sharma–Tripathi, Conjecture 4.3 (2018) — literal refutation and prime-plateau extension

**Status:** full refutation of the printed conjecture, already a direct consequence of the authors' own theorems. The wider range using C-09 is a separate deduction from a repository proof candidate; it is not needed for the refutation. No first-solution or independent novelty claim for the refutation.

## Original statement and source

K. Maran, S. Reddy, D. Sharma and A. Tripathi, *Some Results on a Class of Mixed Van der Waerden Numbers*, Rocky Mountain J. Math. 48 (2018), 885–904, [DOI:10.1216/RMJ-2018-48-3-885](https://doi.org/10.1216/RMJ-2018-48-3-885). [Author-hosted full text](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf#page=16), printed p. 900, Conjecture 4.3. The displayed conjecture and the exact-value theorems below were rechecked on the original page images.

The notation \(w_2(k;r)\) means \(w(2,\ldots,2,k;r)\). For \(r\ge k\ge3\) and \(p\) the largest prime not exceeding \(k\), the printed conjecture asserts both
\[
p-1\le w_2(k+1;r)-w_2(k;r)\le k,
\qquad
p\le w_2(k+1;r+1)-w_2(k;r)\le k.
\]

## 1. Complete refutation without C-09

Corollary 2.6(i),(ii), printed p. 893, and Theorem 2.9, p. 894, of the same article give, for every odd prime \(p\),
\[
w_2(p;p)=p(p-1)+1,\quad
w_2(p;p+1)=p(p-1)+2,\quad
w_2(p+1;p+1)=p^2+3.
\]
Choose \(k=p,\ r=p+1\) in the first assertion. Its difference equals
\[
(p^2+3)-(p(p-1)+2)=p+1>k.
\]
Choose \(k=r=p\) in the second assertion. Its difference equals
\[
(p^2+3)-(p(p-1)+1)=p+2>k.
\]
Both upper bounds are false. For example \(p=3\) gives differences 4 and 5 instead of upper bound 3, using the entries \(w_2(3;3)=7,\ w_2(3;4)=8,\ w_2(4;4)=12\) in the article. The lower inequalities themselves are not refuted by these examples. The universal conjunction as printed is fully false. It is not necessary to assume what the authors intended or speculate about a corrected statement.

## 2. Growing family from C-09

For a prime \(p\), define \(D(p)\) as the first increase of the progression-free maximum above \((p-1)^2\) beyond \(p(p-1)\), as in [the Khodkar–Landman note](khodkar-landman-question-4.md). The exact plateau transfer proves
\[
w_2(p;r)=(p-1)^2+r\qquad(p\le r\le p+D(p)-2).
\]
Theorem 2.8 of Maran et al. (p. 893) implies \(w_2(k;s+1)\ge w_2(k;s)+1\) for \(s\ge k\ge3\). For \(p+1\le r\le p+D(p)-2\), apply this at \(k=p+1\) from \(s=p+1\) onwards:
\[
w_2(p+1;r)\ge p^2+3+r-(p+1)=p^2-p+r+2.
\]
Subtract the plateau value to obtain
\[
w_2(p+1;r)-w_2(p;r)\ge p+1.
\]
Applying the same increment bound once more yields
\[
w_2(p+1;r+1)-w_2(p;r)\ge p+2.
\]
Both upper bounds of Conjecture 4.3 fail for every pair in this range. The second difference also violates its bound at \(r=p\) by Section 1. The proof uses the plateau identity and the published monotonicity inequality; it does not assert exact differences throughout the range.

The repository C-09 argument proposes \(D(p)=\Theta(p/\ln p)\), with lower bound \(p/(1100\ln p)\) for sufficiently large primes ([upper proof](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649), [lower proof](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925)). Thus, subject to that proof's correctness, the common counterexample range has width \(\Theta(p/\ln p)\). No RH or GRH is assumed in the cited proof. This extends the two immediate counterexamples, but the refutation in Section 1 is completely independent of it.

## 3. Classification

- Literal Conjecture 4.3: fully refuted by published 2018 results; classify as a direct established consequence, not a new S-result.
- Growing prime-range counterexamples: direct application of C-09; retain its proof-review and priority caveats and credit the upstream construction.
- The separate Conjectures 4.1 and 4.2 and any corrected version of 4.3 are not resolved by the refutation. The repository's prime-plateau research remains in [issue #84](https://github.com/555tery/quandle-orbit-series/issues/84).

AI-assisted research note, 12 December 2026.
