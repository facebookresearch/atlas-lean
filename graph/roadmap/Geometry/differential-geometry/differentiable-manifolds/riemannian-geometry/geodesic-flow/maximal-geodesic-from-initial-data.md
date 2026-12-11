# Maximal geodesics and smooth dependence on initial data

Let $(M,g)$ be a Riemannian manifold with its Levi–Civita connection. A geodesic is a curve $\gamma:I\to M$ on an interval $I$ whose velocity is parallel along it: $D\dot\gamma/dt=\nabla_{\dot\gamma}\dot\gamma=0$. For every $p\in M$ and every $v\in T_pM$ there is a unique geodesic $\gamma_v$ with $\gamma_v(0)=p$ and $\dot\gamma_v(0)=v$ that no geodesic with the same initial conditions extends to a larger domain: the maximal geodesic with these initial conditions.

The trajectories of the geodesic vector field on $TM$ are exactly the velocity lifts $t\mapsto(\gamma(t),\dot\gamma(t))$ of geodesics. Its maximal flow is smooth on its open domain in $\mathbb R\times TM$.

## Expansion

Separate the coordinate equation for the geodesic field from the theorem on the open domain and smoothness of a maximal flow.

## Depends on

- [Covariant derivative along a curve at a time](../covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)

## Proof depends on

- [Smoothness of the canonical Levi–Civita connection](../levi-civita-connection/cont-mdiff-covariant-derivative-levi-civ.md)
- [Metric compatibility of this connection](../levi-civita-connection/canonical-connection-laws.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Theorem 10.13(b), p. 309 (open domain and regularity of a vector field’s maximal flow); Definition 16.4, equation (∗), Propositions 16.1–16.2 and Definition 16.5, pp. 443–445 (geodesic equation, existence, uniqueness and maximality).

- S. Hensel, [*Riemannian Geometry*](https://www.math.lmu.de/~hensel/teaching/19-rg-script.pdf#page=11), lecture notes of 22 July 2019, pp. 11–12, geodesic field and its trajectories; Theorem 1.15 for smooth dependence near the zero section.
