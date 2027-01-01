# Monotonicity and equality for a negative beam parameter

Let $L>0$ and $\lambda < 0$ be real. Suppose a real function $X\in C^4([0,L])$ satisfies the spatial beam equation

$$
X^{(4)}(x)=\lambda X(x)\qquad (0 < x < L).
$$

Take derivatives at the endpoints from inside the interval. No boundary condition is imposed, and the zero function is allowed. Define

$$
B(x)=X'(x)X''(x)-X(x)X^{(3)}(x).
$$

For every $0\le s < t\le L$, one has $B(s)\le B(t)$, with equality if and only if $X$ vanishes identically on $[s,t]$.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md), for the interior equation and the endpoint derivative convention only.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

Check the sign of the derivative in the interior and the equality case on each nondegenerate subinterval, including subintervals that meet an end of the beam.

## Sources

The result is derived here using the conventions of the linked spatial problem. The following references are for comparison only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=148), Toronto APM346, 7 June 2021 snapshot, §4.2.2, Example 4.2.8, p. 138 (not read; unverified).
- Luigi Provenzano, [*Inequalities between Dirichlet and Neumann eigenvalues of the polyharmonic operators*](https://arxiv.org/pdf/1910.06622v1), arXiv:1910.06622v1, p. 3, Remark 1.2, Dirichlet conditions with $m=2$ on $(0,1)$. *Proc. Amer. Math. Soc.* **147** (2019), 4813–4821 (not read; unverified).
- Davide Buoso and Pedro Freitas, [*Sharp inequalities and asymptotics for polyharmonic eigenvalues*](https://arxiv.org/pdf/2506.12791v1), arXiv:2506.12791v1, p. 2 (1.2) and pp. 8–9 Theorem 2.1, comparing the Dirichlet Laplacian and bilaplacian for $m=t=1$ in (2.5). *Calc. Var. Partial Differential Equations* **64** (2025), article 295 (not read; unverified).
