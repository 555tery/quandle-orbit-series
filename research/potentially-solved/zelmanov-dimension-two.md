# Zelmanov's characteristic-polynomial conjecture: dimension two and rank at least three

**Status:** full proof in dimension 2 for every rank \(n\ge3\), not the unrestricted conjecture. The argument is elementary; its historical novelty is not established.

**Source:** Gelander, [*Aut(F_n) actions on representation spaces*, arXiv:2212.11857v2, §4, p. 8](https://arxiv.org/pdf/2212.11857#page=8) attributes to Zelmanov (1997 meeting, 1999 publication) the claim that a complex representation of a free group whose primitive elements all have the same characteristic polynomial has virtually solvable image. The surrounding discussion usually assumes \(n\ge3\). The original Zelmanov text was not located, so this note states its own precise hypotheses. For comparison see also Gelander's Conjecture 6.2 and Theorem 7.7. The earlier C-137 counterexample in rank 2 is not a counterexample to a rank-at-least-three formulation.

## Theorem

Let \(n\ge3\), and \(\rho:F_n\to GL_2(\mathbb C)\) satisfy the same-characteristic-polynomial condition on every primitive word. Then \(\rho(F_n)\) is conjugate to a subgroup of the upper unitriangular group \(U_2(\mathbb C)\). In particular it is abelian (not merely virtually solvable).

## Proof

Write \(A_i=\rho(x_i)\) for any free basis, and \(t\) and \(\delta\ne0\) for the common trace and determinant of primitive images. Since \(x_i x_j\) is primitive for \(i\ne j\), multiplicativity gives \(\delta^2=\delta\), hence \(\delta=1\).

### 1. No irreducible pair from a proper free factor

This step works in arbitrary finite dimension \(d\ge2\) for the common-trace condition alone. Let \(H\) be the image of a proper free factor, and let \(C\) be the image of a basis element outside it. Then \(xw\) is primitive for each word \(w\) in the factor, so \(\operatorname{tr}(Ch)=\operatorname{tr}(C)\) for every \(h\in H\). If \(H\) were irreducible on \(\mathbb C^d\), Burnside's matrix algebra theorem would give \(\operatorname{span}_{\mathbb C}H=M_d(\mathbb C)\). The span \(I\) of \(h-1\) for \(h\in H\) is a two-sided ideal in \(\operatorname{span}H\), since \(g(h-1)=gh-g\) and \((h-1)g=hg-g\). Irreducibility for \(d\ge2\) ensures \(H\ne\{1\}\), so \(I\ne0\). Simplicity gives \(I=M_d(\mathbb C)\). But the trace equalities give \(\operatorname{tr}(CZ)=0\) for all \(Z\in I\). Nondegeneracy of the trace pairing implies \(C=0\), contradicting invertibility.

Consequently any two basis generators in any free basis have a common invariant line when \(n\ge3\) and \(d=2\).

### 2. A simultaneous invariant line

If every generator image is scalar there is nothing to prove. Choose a nonscalar generator image \(A\). If it has just one eigenline, each other generator preserves that line by Step 1. If \(A\) has two different eigenlines and no line is common to all generators, there must be distinct generator images \(B,C\), where \(B\) preserves the first but not the second, and \(C\) preserves the second but not the first. In the eigenbasis of \(A\) write
\[
B=\begin{pmatrix}b_1&u\\0&b_2\end{pmatrix},\qquad C=\begin{pmatrix}c_1&0\\v&c_2\end{pmatrix},
\]
with \(u,v\ne0\) and all diagonal entries nonzero. The off-diagonal entries of \(BC\) are \(uc_2\) and \(b_2v\), both nonzero. Thus \(BC\) preserves neither eigenline of \(A\). But the Nielsen replacement of the generator of \(B\) by its product with that of \(C\) gives another free basis containing the generators with images \(A,BC\), contradicting Step 1. This proves simultaneous triangularizability.

### 3. The diagonal is trivial

In a simultaneous upper triangular basis, the first diagonal entries give a character \(\chi:F_n\to\mathbb C^\times\), and the second entries are \(\chi^{-1}\) since determinants are 1. All primitive values of \(\chi\) lie in the same set of at most two eigenvalues \(\{\alpha,\alpha^{-1}\}\). For distinct basis generators \(x_i,x_j\), every \(x_i x_j^m\) with \(m\in\mathbb Z\) is primitive. Thus the set \(\{\chi(x_i)\chi(x_j)^m:m\in\mathbb Z\}\) has at most two elements. It follows that every \(\chi(x_j)\) has order at most 2. The common characteristic polynomial therefore has roots either \(1,1\) or \(-1,-1\). The latter is impossible, because the primitive product of two basis generators has first diagonal entry \(1\). Hence \(\chi(x_j)=1\) for all \(j\), and the image is upper unitriangular.

This proves the theorem.

## Further dimension bound

The Step 1 obstruction also gives a necessary rank bound for any *irreducible* common-trace example in dimension \(d\ge2\). Starting with the scalar matrix algebra and adding generator images greedily whenever they lie outside the current unital algebra, the dimension strictly increases at each addition. If the total representation is irreducible, at most \(d^2-1\) generators suffice to span \(M_d(\mathbb C)\) as an algebra (inverses are polynomials in the invertible generator matrices). Thus if \(n\ge d^2\), some proper free factor has irreducible image, contradicting Step 1. This only rules out irreducibility of the full representation; one must not apply the original constant-trace hypothesis to individual constituents of a reducible representation without proving it there.

## Scope and attribution

This is a low-dimensional structural result; it does not resolve the characteristic-polynomial conjecture in arbitrary matrix dimension, the primitive-torsion conjecture of Gelander, or the rank restriction in the original 1999 formulation. Burnside's matrix algebra theorem and Nielsen transformations are classical. Gelander's regular-unipotent theorem covers a related special case, so novelty needs a more detailed comparison. No independent review or formal verification. AI-assisted research.
