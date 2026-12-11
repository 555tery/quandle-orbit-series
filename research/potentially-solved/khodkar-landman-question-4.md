# Khodkar–Landman, §5, Question 4 (2007) — exact mixed van der Waerden numbers in a growing prime range

**Status: partial answer, not a solution for arbitrary k < r.** The transfer below is elementary; its asymptotic range depends on the repository proof of C-09, which remains subject to independent review.

## Original question

A. Khodkar and B. Landman, *Recent Progress in Ramsey Theory on the Integers*, INTEGERS 7(2) (2007), #A20, §5, Question 4, p. 6 ([text](https://studylib.net/doc/10957057/recent-progress-in-ramsey-theory-on-the-integers-abdollah...), [journal volume](https://math.colgate.edu/~integers/vol7-2.html)). They ask for the values of \(w_2(k;r)\) for \(k<r\). Here \(w_2(k;r)=w(2,\ldots,2,k;r)\), with \(r-1\) colors whose forbidden progression length is two and one color whose forbidden progression length is \(k\). The source also gives partial bounds in §6.

## Exact transfer from the prime plateau

Write \(r_p(N)\) for the largest size of a subset of \([1,N]\) containing no positive-step \(p\)-term arithmetic progression and \(\tau_p(N)=N-r_p(N)\) for the minimum size of a transversal of all such progressions. A coloring avoiding the specified monochromatic progressions exists exactly when \(\tau_p(N)\le r-1\): the \(r-1\) colors of forbidden length two can each cover at most one point. Conversely a transversal of size at most \(r-1\) gives such a coloring by assigning its points distinct singleton colors and assigning the complement the remaining color. Consequently
\[
w_2(p;r)=\min\{N:\tau_p(N)\ge r\}.
\]
Moreover \(\tau_p(N)\) is nondecreasing and increases by at most one per added point (restrict a transversal or add the new point).

For a prime \(p\ge3\), put \(W=p(p-1)\) and \(B=(p-1)^2\). The nonmultiples of \(p\) in \([1,W]\) give \(B\) progression-free points: a step smaller than \(p\) meets every residue modulo \(p\), whereas a step at least \(p\) cannot fit. Conversely the \(p-1\) disjoint consecutive blocks of length \(p\) require at least \(p-1\) holes, so \(r_p(W)=B\).

Define the first increase
\[
D(p)=\min\{j\ge1:r_p(W+j)>B\}.
\]
For \(0\le j<D(p)\), monotonicity gives \(r_p(W+j)=B\) and therefore \(\tau_p(W+j)=p-1+j\). For any integer \(p\le r\le p+D(p)-2\), the points \(N=B+r\) and \(N-1\) both belong to this plateau, since their offsets are \(r-p+1\) and \(r-p\), respectively. Thus \(\tau_p(N)=r\) and \(\tau_p(N-1)=r-1\), proving
\[
\boxed{w_2(p;r)=(p-1)^2+r\quad(p\le r\le p+D(p)-2).}
\]

In fact this is the exact initial consecutive range of equality: at \(r=p+D(p)-1\), the candidate \(N=W+D(p)\) has \(r_p(N)\ge B+1\) and hence \(\tau_p(N)\le r-1\), so the formula fails there. This endpoint argument does not require C-09.

## Application of C-09

The repository's proposed analytic theorem C-09 is \(D(p)=\Theta(p/\ln p)\) along primes. In particular its lower bound is \(D(p)\ge p/(1100\ln p)\) for sufficiently large primes. The proofs are recorded in [issue #84, log 9 (upper estimate)](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7263675649) and [log 11 (unrestricted lower estimate)](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7264138925). The latter is essential: a lower estimate restricted to one restored multiple of p would not suffice.

Applying these bounds yields exact values for every sufficiently large prime \(p\) and every integer
\[
p<r\le p+\left\lfloor\frac{p}{1100\ln p}\right\rfloor-2.
\]
More precisely the maximal initial range above \(p\) has length \(D(p)-2=\Theta(p/\ln p)\), conditional only on the correctness of the recorded C-09 proof, not on RH or GRH.

## Scope and attribution

This is a growing family of exact values, not an algorithm or formula for all composite \(k\) or all \(r>k\), and not a resolution of the original Question 4. The plateau transfer is a direct consequence of the coloring definition. Earlier values and lower bounds are credited to Khodkar–Landman and Maran–Reddy–Sharma–Tripathi ([2018 article](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf), Theorem 2.1, Corollary 2.6). Credit the upstream grouped-step construction to igor9silva ([pinned source](https://github.com/igor9silva/open-math-agents/tree/5d69175e7bb3567f2906c3c437d5029ce904b7a9/research/erdos142/sublinear-prime-offset)). See [C-09 audit](../../RESULTS_NOVELTY_AUDIT_2026-12-11.md#c-09--c-pass-2). The full analytic proof was not independently replayed in this indexing pass; no priority or new Lean certification is claimed.

Related: [Maran et al., Conjecture 4.3](maran-conjecture-4-3.md). AI-assisted research.
