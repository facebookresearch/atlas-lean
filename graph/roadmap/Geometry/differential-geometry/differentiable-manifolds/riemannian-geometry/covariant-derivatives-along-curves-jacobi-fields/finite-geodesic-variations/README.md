# Jacobi fields from geodesic variations

On a Riemannian manifold with its Levi-Civita connection, vary a geodesic $\gamma:[0,1]\to M$ smoothly through geodesics. The variation field $J$ along $\gamma$ satisfies $D_t^2J=R(\dot\gamma,J)\dot\gamma$ for the convention $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$. For the radial geodesics $t\mapsto\exp_p(t(v+sw))$ from a fixed point $p$, with $\exp_pv$ defined, the variation field is the unique Jacobi field along that ray with initial value zero and initial covariant derivative $w$.

## Idea

One parameter runs along each geodesic; the other chooses which geodesic to follow. Curvature measures the difference between the two orders of covariant differentiation.

## Statements

- [The Jacobi equation and its fixed-base initial data](variation-field.md)
- [Curvature in a two-parameter family](curvature-commutator.md) — the curvature identity for arbitrary smooth fields along the family.

## Sources

Source: J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, vol. I, 9 October 2025, [Definition 17.11 (p. 502), Definition 17.13 and Proposition 17.20 (pp. 509–510), Proposition 17.23 (pp. 513–514)](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=509), for geodesic variations and the uniquely determined radial Jacobi field.
