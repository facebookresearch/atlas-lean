# Bonnet's fundamental theorem of surfaces

Given smooth positive-definite first fundamental form coefficients $(E, F, G)$ and symmetric second fundamental form coefficients $(e, f, g)$ on a simply connected domain $U \subseteq \mathbb{R}^2$ satisfying the Gauss and Codazzi–Mainardi equations, there exists a smooth immersion $X : U \to \mathbb{R}^3$ realizing them, unique up to orientation-preserving Euclidean rigid motion.

Let $U \subseteq \mathbb{R}^2$ be a nonempty, connected, simply connected open set, and let $E, F, G, e, f, g \in C^\infty(U)$ satisfy $E > 0$, $G > 0$, and $EG - F^2 > 0$ on $U$. Assume that $(E, F, G)$ and $(e, f, g)$ satisfy the Gauss equation and both Codazzi–Mainardi equations identically on $U$.

Then:

1. (**Existence.**) There exists a smooth immersion $X : U \to \mathbb{R}^3$ whose induced first fundamental form has coefficients $(E, F, G)$ and whose second fundamental form (with respect to $N = (X_u \times X_v)/\|X_u \times X_v\|$) has coefficients $(e, f, g)$.
2. (**Uniqueness.**) If $\widetilde{X} : U \to \mathbb{R}^3$ is any other smooth immersion with the same first and second fundamental form coefficients on $U$, then there exist a unique rotation $A \in \mathrm{SO}(3)$ and translation $b \in \mathbb{R}^3$ such that $\widetilde{X}(u, v) = A X(u, v) + b$ for all $(u, v) \in U$.

## Depends on

- [Gauss and Codazzi–Mainardi equations](gauss-codazzi-mainardi-equations.md)

## Proof depends on

- [Gauss and Codazzi–Mainardi equations](gauss-codazzi-mainardi-equations.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Sources

- M. P. do Carmo, [*Differential Geometry of Curves and Surfaces*](https://store.doverpublications.com/products/9780486806990), Prentice-Hall, 1976 (rev. 2nd ed., Dover, 2016), §4-3, Theorem 2, pp. 236–238.
- K. Tenenblat, [*On isometric immersions of Riemannian manifolds*](https://doi.org/10.1007/BF02584682), Bol. Soc. Brasil. Mat. 2 (1971), 23–36 (global simply connected integration).
- M. Spivak, *A Comprehensive Introduction to Differential Geometry*, Vol. 3, 3rd ed., Publish or Perish, 1999, Ch. 2, Theorem 20; A. Pressley, [*Elementary Differential Geometry*](https://doi.org/10.1007/978-1-84882-891-9), 2nd ed., Springer, 2010, Ch. 10, §10.1.
