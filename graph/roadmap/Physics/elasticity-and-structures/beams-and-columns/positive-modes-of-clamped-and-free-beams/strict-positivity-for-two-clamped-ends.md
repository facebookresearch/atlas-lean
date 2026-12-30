# Every spatial eigenvalue of a doubly clamped beam is positive

Let $L>0$ and let $\lambda\in\mathbb R$ be a [spatial eigenvalue](spatial-modes-with-like-beam-ends.md) for two clamped ends. Thus some real $X\in C^4([0,L])$, not identically zero on this interval, satisfies

$$
X^{(4)}(x)=\lambda X(x)\quad(0<x<L),\qquad X(0)=X'(0)=X(L)=X'(L)=0,
$$

with slopes taken from inside the interval. Then $\lambda>0$. In particular, at $\lambda=0$ only the zero shape satisfies these equations.

## Depends on

- [Spatial modes with like beam ends](spatial-modes-with-like-beam-ends.md)

## Proof depends on

- [Taylor's theorem with the Lagrange remainder](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md), at order three for the zero parameter.
- [Differentiating polynomial functions](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/differentiation-of-polynomial-functions/evaluating-the-formal-derivative.md), for the slopes of the cubic.
- [Product rule](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md) and [mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), for the sign argument when $\lambda<0$.

## Expansion

Treat the four clamped traces of a cubic separately from the negative-parameter case. For the latter, examine the variation of $X'X''-XX^{(3)}$ between the clamps.

## Sources

The result is derived here using the conventions of the linked spatial problem. The following references are for comparison only.

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=148), Toronto APM346, 7 June 2021 snapshot, §4.2.2, Example 4.2.8, p. 138 (not read; unverified).
- Luigi Provenzano, [*Inequalities between Dirichlet and Neumann eigenvalues of the polyharmonic operators*](https://arxiv.org/pdf/1910.06622v1), arXiv:1910.06622v1, p. 3, Remark 1.2, Dirichlet conditions with $m=2$ on $(0,1)$. *Proc. Amer. Math. Soc.* **147** (2019), 4813–4821 (not read; unverified).
- Davide Buoso and Pedro Freitas, [*Sharp inequalities and asymptotics for polyharmonic eigenvalues*](https://arxiv.org/pdf/2506.12791v1), arXiv:2506.12791v1, p. 2 (1.2) and pp. 8–9 Theorem 2.1, comparing the Dirichlet Laplacian and bilaplacian for $m=t=1$ in (2.5). *Calc. Var. Partial Differential Equations* **64** (2025), article 295 (not read; unverified).
