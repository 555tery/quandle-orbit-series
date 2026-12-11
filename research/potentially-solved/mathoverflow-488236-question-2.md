# MathOverflow 488236, Question 2 — trivial quandle covers

Source: [Trivial quandle covers, Question 2](https://mathoverflow.net/questions/488236/trivial-quandle-covers), 21 February 2025. Left-quandle convention. The visible answer checked on 12 December 2026 explicitly leaves Question 2 unanswered.

**Status:** full negative answer in the unrestricted scope of the question; AI-assisted draft, independent review and historical priority pending. The disjoint-union construction is standard (also used in Q-01); this is a new application in this research programme, not an implication of Q-01.

## 1. Counterexample with two-element fibre

Let X be the trivial quandle on {a,b,c}, and let Y have left translations L_a=L_b=id and L_c=(a b). These define a quandle: each translation fixes its own element, and L_{x*y}=L_x L_y L_x^{-1}, since all translations preserve {a,b} and {c}. Form Q as the disjoint union of X_n and Y_n for all n>=0, with cross-component operations x*y=y. This is a quandle, by checking the left-translation identity componentwise.

Take S={0,1}, sigma=(0 1), and beta_{c,a}=beta_{c,b}=sigma within X_0, with all other values identity. Every left translation of Q preserves membership in each of the singleton subsets {a_0},{b_0},{c_0}, so beta_{x*y,x*z}=beta_{y,z} and beta_{x,y*z}=beta_{x,z}. The cocycle identity follows from commutativity of the values, and beta_{x,x}=id.

The extension over X_0 is isomorphic to Y times the trivial quandle S. The map is (a,0)->(a,0), (a,1)->(b,0), (b,0)->(a,1), (b,1)->(b,1), (c,s)->(c,s). The only nonidentity left translations are those above c, and this bijection conjugates their two transpositions. Cross-component actions remain trivial. Thus replacing X_0 times S by one additional copy of Y times S leaves the countably infinite multiplicities of both types unchanged. An explicit matching sends each X_n (n>=1) to X_{n-1}, the modified X_0 to Y_0, and Y_n to Y_{n+1}. Hence the total extension is abstractly isomorphic to Q times the trivial S.

However beta cannot be cohomologous to the identity: c*a=a, so a change of section at this pair would require gamma(a) sigma gamma(a)^{-1}=id, impossible.

## 2. Finite base, countable fibre

Let Q={a,b,c,d} with L_c=(b d) and all other left translations identity, and let S be the nonnegative integers. The left-translation identity holds since translations preserve {c} and its complement. Put beta_{c,a}=(0 1) and all other values identity. The same invariant-singleton and commutativity argument verifies the cocycle identity.

An isomorphism to the trivial extension is given by
- (a,0)->(b,0), (a,1)->(d,0);
- (a,n+2)->(a,n), (b,n)->(b,n+1), (d,n)->(d,n+1), (c,n)->(c,n) for n>=0.

This is a bijection preserving the set of elements with nonidentity left translations (exactly those above c), and it intertwines the unique nonidentity translation: the extra swap over a is sent to the swap at level zero over b,d; all other b,d swaps shift up one level. Again c*a=a and beta_{c,a} is nonidentity, so no cohomology to the trivial cocycle exists.

## 3. Positive result for finite fibre and finitely many inner orbits

Let Q have finitely many Inn(Q)-orbits and let S be finite nonempty. If E=Q times_beta S is abstractly isomorphic to the trivial extension, then beta is cohomologous to the identity.

Indeed, projection p:E->Q intertwines left translations and their inverses. Each orbit of E projects onto an entire orbit O of Q, since each base translation has a lift. Consequently at most |S| orbits of E lie above O: each meets every fibre above O. The trivial extension has exactly |S| times the number of orbits of Q. Abstract isomorphism forces this same number for E, and finiteness forces equality in every O. Each orbit over O therefore meets every fibre in exactly one point.

Label the orbits over each O bijectively by S, and define gamma(y)(s) to be the label of the orbit of (y,s). This is a permutation of S. Since (y,s) and (x*y,beta_{x,y}(s)) lie in the same orbit, gamma(x*y) beta_{x,y}=gamma(y). This is precisely cohomology to the identity. Conversely, such a cohomology gives a fibre-preserving isomorphism.

In particular no counterexample has both base and fibre finite. Compare [Bonatto, On simply connected quandles, Corollary 2.4](https://arxiv.org/abs/2504.19109), cited in the MathOverflow answer for finite connected bases and arbitrary fibres. We do not assert novelty of the positive result independently of a full literature audit.

## Scope and attribution

Question 2 is answered negatively by either example; the two examples and the finite-orbit theorem are not three independent external problems. No claim about the infinite connected base / infinite fibre case or first historical solution is made.
