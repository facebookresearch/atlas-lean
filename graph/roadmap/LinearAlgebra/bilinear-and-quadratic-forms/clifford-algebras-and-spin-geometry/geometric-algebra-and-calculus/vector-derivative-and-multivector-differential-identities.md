# Vector derivative and multivector differential identities

The vector derivative $\nabla = \sum_k e^k \partial_k$ acts on multivector fields as a grade-shifting first-order differential operator whose contraction and outer parts unify gradient, divergence, curl, exterior derivative, and codifferential, and whose square is the Laplacian or d'Alembertian.

Let $U \subseteq \mathbb{R}^{p, q}$ ($n = p + q \ge 1$) be an open set in a real nondegenerate quadratic space with basis $\{e_1, \dots, e_n\}$ and reciprocal basis $\{e^1, \dots, e^n\}$ defined by $e^j \cdot e_k = \delta^j_k$. For any $C^1$ multivector field $F : U \to C\ell(p, q)$, the **vector derivative** (or flat Dirac operator) acting from the left is

$$
\nabla F(x) = \sum_{k=1}^n e^k\, \frac{\partial F}{\partial x^k}(x),
$$

which is independent of the choice of basis. Writing $a \cdot \nabla F = D_a F$ for the directional derivative along $a \in \mathbb{R}^{p, q}$, $\nabla F$ splits into its contraction (**divergence**) and outer (**curl**) parts:

$$
\nabla F = \nabla \lrcorner F + \nabla \wedge F, \qquad \nabla \lrcorner F = \sum_{k=1}^n e^k \lrcorner \partial_k F, \qquad \nabla \wedge F = \sum_{k=1}^n e^k \wedge \partial_k F.
$$

For $C^2$ fields, equality of mixed partials yields:

1. **Nilpotency of curl and divergence:** $\nabla \wedge (\nabla \wedge F) = 0$ and $\nabla \lrcorner (\nabla \lrcorner F) = 0$.
2. **Wave / Laplace square:** The square $\nabla^2 F = \nabla(\nabla F)$ is a scalar differential operator equal to

$$
\nabla^2 F = \sum_{j,k=1}^n (e^j \cdot e^k)\, \partial_j \partial_k F,
$$

which equals the Euclidean Laplacian $\Delta$ in $\mathbb{R}^{n, 0}$ and the d'Alembertian $\square = \partial_t^2 - \Delta_{\mathbb{R}^3}$ in Minkowski space $\mathbb{R}^{1, 3}$. Under identification of Euclidean multivector fields with differential forms, $\nabla \wedge$ corresponds to the exterior derivative $d$ and $-\nabla \lrcorner$ corresponds to the metric codifferential $\delta$ (with the sign convention $d\delta + \delta d = -\nabla^2 = -\Delta$).

## Depends on

- [Inner and outer decomposition of the geometric product](geometric-product-inner-and-outer-decomposition.md)
- [Left contraction algebra and pseudoscalar duality](left-contraction-and-blade-duality.md)

## Proof depends on

- [Inner and outer decomposition of the geometric product](geometric-product-inner-and-outer-decomposition.md)
- [Left contraction algebra and pseudoscalar duality](left-contraction-and-blade-duality.md)

## Sources

- D. Hestenes and G. Sobczyk, [*Clifford Algebra to Geometric Calculus*](https://doi.org/10.1007/978-94-009-6292-7), D. Reidel / Springer, 1984, Ch. 2.
- C. Doran and A. Lasenby, [*Geometric Algebra for Physicists*](https://doi.org/10.1017/CBO9780511807497), Cambridge University Press, 2003, Ch. 6, §§6.1–6.2 (pp. 168–177).
