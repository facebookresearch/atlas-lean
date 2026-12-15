# The Jacobi equation of a geodesic variation

Let $(M,g)$ be a Riemannian manifold with its Levi-Civita connection and let $\gamma:[0,1]\to M$ be a geodesic. A geodesic variation of $\gamma$ is a smooth map $\alpha:(-\epsilon,\epsilon)\times[0,1]\to M$, $\epsilon>0$, with $\alpha(0,t)=\gamma(t)$ for all $t\in[0,1]$, such that for every $u\in(-\epsilon,\epsilon)$ the curve $t\mapsto\alpha(u,t)$ is a geodesic. Its variation field $J(t)=\partial_u\alpha(0,t)$ is a Jacobi field along $\gamma$:

$$D_t^2J=R(\dot\gamma,J)\dot\gamma.$$

Here $R(U,V)=[\nabla_U,\nabla_V]-\nabla_{[U,V]}$ with the usual vector-field bracket. For the radial variation, let $p\in M$ and $v,w\in T_pM$ with $\exp_pv$ defined, and put $\gamma(t)=\exp_p(tv)$. The field $J(t)=(d\exp_p)_{tv}(tw)=\partial_s\exp_p(t(v+sw))|_{s=0}$, $0\le t\le1$, is the unique Jacobi field along $\gamma$ with $J(0)=0$ and $D_tJ(0)=w$.

## Depends on

- [Covariant derivative along a curve at a time](../has-covariant-deriv-along.md)
- [The Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)

## Proof depends on

- [Commuting covariant derivatives of a field along a two-parameter map](curvature-commutator.md)
- [Christoffel symbols of the metric](../../levi-civita-connection/christoffel.md)
- [Symmetry of mixed partial derivatives](../../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md)

## Sources

Source: J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, vol. I, 9 October 2025, [Definition 17.11 (p. 502), Definition 17.13 and Proposition 17.20 (pp. 509–510), Proposition 17.23 (pp. 513–514)](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=509), for geodesic variations and the uniquely determined radial Jacobi field.

Source: J. Gallier and J. Quaintance, *Differential Geometry and Lie Groups: A Computational Perspective*, vol. I, 9 October 2025, [Definition 17.2 (p. 483), Proposition 16.7 (p. 451)](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf#page=483), for the opposite curvature convention and the torsion-free interchange.
