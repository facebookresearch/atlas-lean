# Gauss and Codazzi–Mainardi equations

On any regular $C^3$ coordinate patch $X : U \to S \subset \mathbb{R}^3$ of an oriented surface, equality of mixed third partial derivatives yields the Gauss equations expressing $E K$, $F K$, and $G K$ purely via the Christoffel symbols of $I$ and the Codazzi–Mainardi equations linking derivatives of $(e, f, g)$ to $(E, F, G)$.

Let $X : U \to S \subset \mathbb{R}^3$ be a $C^3$ regular patch on an open set $U \subseteq \mathbb{R}^2$ with unit normal $N$, first fundamental form $(E, F, G)$ ($EG - F^2 > 0$), second fundamental form $(e, f, g)$, Gaussian curvature $K = (eg - f^2)/(EG - F^2)$, and Christoffel symbols $\Gamma_{ij}^k$ ($i, j, k \in \{1, 2\}$) determined by $X_{u_i u_j} = \sum_{k=1}^2 \Gamma_{ij}^k X_{u_k} + \mathrm{II}_{ij} N$.

**Gauss equations.** Matching tangential components of $(X_{uu})_v = (X_{uv})_u$ and $(X_{vv})_u = (X_{uv})_v$ yields:

$$E K = \partial_v \Gamma_{11}^2 - \partial_u \Gamma_{12}^2 + \Gamma_{11}^1 \Gamma_{12}^2 + \Gamma_{11}^2 \Gamma_{22}^2 - \Gamma_{12}^1 \Gamma_{11}^2 - (\Gamma_{12}^2)^2,$$

$$G K = \partial_u \Gamma_{22}^1 - \partial_v \Gamma_{12}^1 + \Gamma_{22}^1 \Gamma_{11}^1 + \Gamma_{22}^2 \Gamma_{12}^1 - (\Gamma_{12}^1)^2 - \Gamma_{12}^2 \Gamma_{22}^1,$$

$$-F K = \partial_v \Gamma_{11}^1 - \partial_u \Gamma_{12}^1 + \Gamma_{11}^2 \Gamma_{22}^1 - \Gamma_{12}^2 \Gamma_{12}^1 = \partial_u \Gamma_{22}^2 - \partial_v \Gamma_{12}^2 + \Gamma_{22}^1 \Gamma_{11}^2 - \Gamma_{12}^1 \Gamma_{12}^2.$$

**Codazzi–Mainardi equations.** Matching normal components of $(X_{uu})_v = (X_{uv})_u$ and $(X_{vv})_u = (X_{uv})_v$ yields:

$$e_v - f_u = e \Gamma_{12}^1 + f(\Gamma_{12}^2 - \Gamma_{11}^1) - g \Gamma_{11}^2, \qquad f_v - g_u = e \Gamma_{22}^1 + f(\Gamma_{22}^2 - \Gamma_{12}^1) - g \Gamma_{12}^2.$$

## Depends on

- [First fundamental form of an embedded surface](first-fundamental-form-of-a-surface.md)
- [Second fundamental form, shape operator, and curvatures of a surface](second-fundamental-form-and-gauss-map.md)
- [Christoffel symbols of a metric on $\mathbb{R}^n$](../../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/christoffel.md)

## Proof depends on

- [First fundamental form of an embedded surface](first-fundamental-form-of-a-surface.md)
- [Second fundamental form, shape operator, and curvatures of a surface](second-fundamental-form-and-gauss-map.md)
- [Christoffel symbols of a metric on $\mathbb{R}^n$](../../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/christoffel.md)

## Sources

- M. P. do Carmo, [*Differential Geometry of Curves and Surfaces*](https://store.doverpublications.com/products/9780486806990), Prentice-Hall, 1976 (rev. 2nd ed., Dover, 2016), §4-3, Equations (3)–(5), pp. 231–234.
- A. Pressley, [*Elementary Differential Geometry*](https://doi.org/10.1007/978-1-84882-891-9), 2nd ed., Springer, 2010, Ch. 10, §10.2, pp. 253–257.
