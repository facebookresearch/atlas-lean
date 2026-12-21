# Maximal geodesics and smooth dependence on initial data

Let $(M,g)$ be a Riemannian manifold with its Levi–Civita connection. A geodesic is a curve $\gamma:I\to M$ on an interval $I$ whose velocity is parallel along it: $D\dot\gamma/dt=\nabla_{\dot\gamma}\dot\gamma=0$. For every $p\in M$ and every $v\in T_pM$ there is a unique geodesic $\gamma_v$ with $\gamma_v(0)=p$ and $\dot\gamma_v(0)=v$ that no geodesic with the same initial conditions extends to a larger domain: the maximal geodesic with these initial conditions.

The trajectories of the geodesic vector field on $TM$ are exactly the velocity lifts $t\mapsto(\gamma(t),\dot\gamma(t))$ of geodesics. Its maximal flow is smooth on its open domain in $\mathbb R\times TM$.

## Expansion

- Prove that, in a chart $(U,\varphi)$ of $M$ with $u_i=\mathrm{pr}_i\circ\varphi\circ\gamma$ and Christoffel symbols $\Gamma^k_{ij}$ of the Levi–Civita connection, a curve $\gamma$ in $U$ is a geodesic if and only if $\dfrac{d^2u_k}{dt^2}+\sum_{i,j}\Gamma^k_{ij}\dfrac{du_i}{dt}\dfrac{du_j}{dt}=0$ for $k=1,\dots,n$ (Gallier and Quaintance, 2025, §16.1, equation (∗), p. 444).
- Prove that the domain of the maximal flow of a smooth vector field on a smooth manifold is open in $\mathbb R\times M$ and that the flow is smooth on it (used without proof in Gallier and Quaintance, 2025, §10.3, Theorem 10.13(b), p. 309, citing Lang, 1999, and Warner, 1983).

## Depends on

- [Covariant derivative along a curve at a time](../covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)

## Proof depends on

- [Smoothness of the canonical Levi–Civita connection](../levi-civita-connection/cont-mdiff-covariant-derivative-levi-civ.md)
- [Metric compatibility of this connection](../levi-civita-connection/canonical-connection-laws.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), vol. I, 9 October 2025, Theorem 10.13(b), p. 309 (open domain and regularity of a vector field’s maximal flow); Definition 16.4, equation (∗), Propositions 16.1–16.2 and Definition 16.5, pp. 443–445 (geodesic equation, existence, uniqueness and maximality).

- S. Hensel, [*Riemannian Geometry*](https://www.math.lmu.de/~hensel/teaching/19-rg-script.pdf#page=11), lecture notes of 22 July 2019, pp. 11–12, geodesic field and its trajectories; Theorem 1.15 for smooth dependence near the zero section.
