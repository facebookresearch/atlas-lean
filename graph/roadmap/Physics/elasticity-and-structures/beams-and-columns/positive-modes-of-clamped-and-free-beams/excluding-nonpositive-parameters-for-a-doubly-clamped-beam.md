# Excluding nonpositive parameters for a doubly clamped beam

Let $L>0$ and $\lambda\in\mathbb R$. Suppose a real function $X\in C^4([0,L])$ satisfies

$$
X^{(4)}(x)=\lambda X(x)\quad (0 < x < L),\qquad
X(0)=X'(0)=X(L)=X'(L)=0.
$$

The slopes at $0$ and $L$ are taken from the right and left, respectively. No regularity outside the interval is required.

If $X$ is not identically zero on $[0,L]$, then $\lambda>0$. Thus every [spatial eigenvalue](spatial-modes-with-like-beam-ends.md) for two clamped ends is positive. In particular, at $\lambda=0$ the only solution is the zero shape, which is not an eigenfunction.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)

## Proof depends on

- [Cubic beam profiles and endpoint derivatives at zero parameter](cubic-profiles-at-zero-with-endpoint-traces.md)
- [Evaluating the formal derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md)
- [Error of Hermite interpolation](../../../../Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/hermite-interpolation-error.md), for uniqueness with values and slopes prescribed at two distinct nodes.
- [Monotonicity and equality for a negative beam parameter](monotonicity-and-equality-for-a-negative-beam-parameter.md)

## Expansion

Separate the four clamped traces of a polynomial of degree at most three from the negative-parameter case. In the latter case compare the endpoint values of $X'X''-XX^{(3)}$.

## Sources

The result is derived here using the conventions of the linked spatial problem. The following references are for comparison only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=148), Toronto APM346, 7 June 2021 snapshot, §4.2.2, Example 4.2.8, p. 138 (not read; unverified).
- Luigi Provenzano, [*Inequalities between Dirichlet and Neumann eigenvalues of the polyharmonic operators*](https://arxiv.org/pdf/1910.06622v1), arXiv:1910.06622v1, p. 3, Remark 1.2, Dirichlet conditions with $m=2$ on $(0,1)$. *Proc. Amer. Math. Soc.* **147** (2019), 4813–4821 (not read; unverified).
- Davide Buoso and Pedro Freitas, [*Sharp inequalities and asymptotics for polyharmonic eigenvalues*](https://arxiv.org/pdf/2506.12791v1), arXiv:2506.12791v1, p. 2 (1.2) and pp. 8–9 Theorem 2.1, comparing the Dirichlet Laplacian and bilaplacian for $m=t=1$ in (2.5). *Calc. Var. Partial Differential Equations* **64** (2025), article 295 (not read; unverified).
