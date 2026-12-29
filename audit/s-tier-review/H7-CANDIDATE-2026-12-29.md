# Separate follow-up candidate: Hirsch-minimal global commutator width discrepancy

29 December 2026, discovered independently by several reviewers during S-033. This is a mathematical draft for subsequent Astra review, not proof-certified or assigned a novelty tier. The original [Hirsch-9 card](../../wiki/results/U-20261228-4812.md) stays unchanged in scope.

## Statement

Let N be the free class-two nilpotent group on four generators x_i and c_ij=[x_i,x_j] (i<j). Set
\[
H=N/\langle c_{12},c_{14},c_{13}^2c_{24}^3\rangle,
\qquad z=c_{13}^{-1}c_{24}^{-1}.
\]
Proposed: H is torsion-free of class two, generated minimally by four generators, with Hirsch length 7 and H'≅Z³. Its integral, profinite and rational Malcev commutator widths are respectively 2,1,1. The generator count and Hirsch length are globally minimal among finitely generated torsion-free class-two groups of commutator width >1.

## Draft argument and exact membership

In the central lattice Λ²Z⁴ the three relation vectors e12, e14, 2e13+3e24 span a primitive rank-three sublattice (gcd(2,3)=1). Hence H is an extension of Z⁴ by Z³, torsion-free, with h=7 and derived group generated freely by z, v=c23, w=c34. The relation implies c13=z^(−3), c24=z². For a target z^α v^β w^γ, every lift in the original lattice is
\[
s e_{12}+(2t-\alpha)e_{13}+u e_{14}+\beta e_{23}+(3t-\alpha)e_{24}+\gamma e_{34}.
\]
The classical necessary and sufficient [Liebeck Plücker criterion, Theorem 1](https://doi.org/10.1017/S0017089500002688) is the existence of integers s,u,t satisfying
\[
s\gamma+u\beta=(2t-\alpha)(3t-\alpha).
\]
If β=γ=0, this holds exactly when 2 or 3 divides α. If at least one of β,γ is nonzero, take d=gcd(β,γ)>0. For each prime power dividing d choose t as α/3 at p=2 and α/2 otherwise, modulo that power; CRT combines them. The product on the right is divisible by d and Bézout yields s,u. Thus the only noncommutators in H' are z^α with gcd(α,6)=1. In particular z is not a commutator, but it is visibly a product of two. All elements have integral width at most two since H is a quotient of the free rank-four class-two group, whose width is floor(4/2)=2 (Allambergenov–Roman'kov, also [Roman'kov 2016, Proposition 11](https://www.mathnet.ru/links/e7de2abe3ef0961e5417718cd5aea6d6/smj2789.pdf#page=6)).

Over Q, the bracket with e3 maps e1,e2,e4 onto nonzero multiples of z, v, w; it is surjective onto the rational derived group. Consequently every rational derived element is one commutator. For any finite quotient of H, its finite derived group is central and at most 3-generated; apply [Rodney 1977, Theorem A](https://doi.org/10.1017/S1446788700020073). All finite quotient derived elements are single commutators. In the profinite completion the continuous commutator map has compact image, and all elements of the (closed) derived group project to a single commutator in every finite quotient; compactness/FIP gives one commutator in the completion. This also identifies the algebraic derived subgroup with the closed one. H is residually finite and embeds in its rational Malcev completion, so z survives nontrivially and the global widths are exactly 2/1/1. 

For minimality, let L be any finitely generated torsion-free class-two group with width>1. L/Z(L) is a torsion-free finitely generated abelian group: if g^m is central, [g,h]^m=1 for every h, and torsion-freeness gives g central. If its rank is ≤3, lifts of the basis together with central elements generate L and all commutators belong to the subgroup on the ≤3 lifts; Liebeck's Theorem 1 implies width one. Thus rank(L/Z(L))≥4. By his Theorem 2, rank(L')≥3 and hence rank Z(L)≥3. It follows h(L)≥7 and at least four generators are necessary. The candidate H attains both lower bounds.

## Priority and caution

The h=7 witness is a quotient of our original candidate; it does not depend on a new general local-global theorem. [Guralnick 1978, §4 p.162](https://doi.org/10.1017/S0017089500003578) already uses the coprime-linear-factor determinant obstruction and **explicitly answers** Liebeck's unrestricted rank-three question in a torsion-bearing group. Its example with n=2 has derived group Z²×C_{m1m2}; the specific obstructing target is torsion and disappears on rationalization. No claim to solve that historical question is justified here. [Roman'kov 2016](https://doi.org/10.1515/jgth-2016-0504) already implies the general torsion-free pointwise Hasse phenomenon via his Diophantine encoding. The potentially new conjunction is a torsion-free example with precise global widths 2/1/1, full elementary commutator-membership classification and sharp h=7. No exact earlier match was found during S-033, not an exhaustive priority check. Requires independent mathematical verification and later novelty assessment; no new ID assigned.
