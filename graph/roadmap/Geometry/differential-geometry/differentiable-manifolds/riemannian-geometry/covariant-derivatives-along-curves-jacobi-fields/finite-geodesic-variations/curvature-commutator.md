# Curvature in a two-parameter family

Let $(M,g)$ be a Riemannian manifold with its Levi-Civita connection, and let $F:U\to M$ be a smooth parametrised surface, with $U$ open in $\mathbb R^2$ and parameters $(s,t)$. A smooth field $Z$ along $F$ takes its value at $(s,t)$ in $T_{F(s,t)}M$; it need not be the restriction of a vector field on $M$. Write $D_t,D_s$ for covariant differentiation along the coordinate curves. With $T=\partial_tF$, $S=\partial_sF$, one has at every parameter point

$$D_tD_s Z-D_sD_t Z=R(T,S)Z,$$

where $R(X,Y)=[\nabla_X,\nabla_Y]-\nabla_{[X,Y]}$ uses the usual vector-field bracket. The map $F$ need not be an immersion.

## Depends on

- [Covariant derivative along a curve at a time](../has-covariant-deriv-along.md)
- [The Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)

## Proof depends on

- [Coordinate curvature of a connection](../../levi-civita-connection/curvature.md)
- [Symmetry of mixed partial derivatives](../../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

Source: J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, vol. I, 9 October 2025, [Definition 17.2, p. 483; Proposition 17.4, pp. 487–488](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=487), for the commutator; the authors use the negative of the curvature convention on this page.
