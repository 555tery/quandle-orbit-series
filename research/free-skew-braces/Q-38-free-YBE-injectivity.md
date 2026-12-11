# A negative answer to Question 3.9 on free YBE solutions

Research note Q-38. Draft for mathematical review (12 December 2026).

**Abstract.** A free nondegenerate bijective set-theoretic solution of the Yang--Baxter equation on any nonempty set is not injective in its structure group. Two distinct terms with the same canonical image are separated by a two-element solution.

## 1. Statement

Let $(F,r)$ be the free nondegenerate bijective set-theoretic solution of the Yang--Baxter equation on a nonempty set $X$. Write $r(a,b)=(\lambda_a(b),\rho_b(a))$. Let $G(F,r)$ be its structure group, with generators $j(a)$ for $a\in F$ and defining relations

$$
j(a)j(b)=j(\lambda_a(b))j(\rho_b(a)).
$$

A solution is called injective if the canonical map $j:F\to G(F,r)$ is injective. Question 3.9 of Jespers, Letourmy, Properzi, Trombetti and Van Antwerpen asks about injectivity of the unrestricted free solution.

**Theorem.** If $X$ is nonempty, the canonical map $j$ is not injective.

## 2. Proof

Choose $x\in X$, and consider the terms

$$
y=\lambda_x^{-1}(x),\qquad z=\rho_y(x).
$$

By construction $r(x,y)=(x,z)$. The defining relation of the structure group gives $j(x)j(y)=j(x)j(z)$. Cancellation in the group yields

$$
j(y)=j(z).
$$

It remains to show that $y\ne z$ in the free solution itself.

On the set $C=\{0,1\}$, define

$$
r_C(a,b)=(b,1-a).
$$

The left maps are the identity and the right maps are the transposition of $0$ and $1$. Both are bijections, and $r_C^{-1}(u,v)=(1-v,u)$, so the solution is nondegenerate and bijective. To check the Yang--Baxter equation directly, both compositions $r_{12}r_{23}r_{12}$ and $r_{23}r_{12}r_{23}$ take $(a,b,c)$ to

$$
(c,1-b,a).
$$

Thus $(C,r_C)$ is an object of the unrestricted category.

Assign $x$ to $0$ and every other generator to $0$ as well. By the universal property of the free solution, there is a morphism $f:F\to C$ extending this assignment. A solution morphism preserves the left and right maps and their inverses by the uniqueness of inverse images. Hence

$$
f(y)=\lambda_0^{-1}(0)=0,\qquad
f(z)=\rho_0(0)=1.
$$

The distinct images imply $y\ne z$ in $F$. Together with $j(y)=j(z)$, this proves the theorem.

## 3. Scope

This gives a negative answer in the unrestricted category of nondegenerate bijective solutions. It does not assert noninjectivity of free strong biquandles or of free objects in a subvariety that excludes the displayed two-element solution. In particular, the two-element solution has no fixed crossing pair of the form $r_C(a,b)=(a,b)$ and should not be treated as a strong biquandle.

This argument is independent of the free-table construction used for Q-21. It is a research draft and makes no claim of historical priority or independent peer review.

## References and provenance

- Jespers, Letourmy, Properzi, Trombetti and Van Antwerpen, *Free Skew Braces and Free Solutions of the Yang--Baxter Equation*, Question 3.9, arXiv:2606.27056v2 (2026): https://arxiv.org/abs/2606.27056v2
- Original counterexample: https://github.com/555tery/quandle-orbit-series/issues/64#issuecomment-7164042197
