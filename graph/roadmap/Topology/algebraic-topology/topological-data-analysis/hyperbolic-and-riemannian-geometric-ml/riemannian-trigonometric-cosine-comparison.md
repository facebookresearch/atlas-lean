# Trigonometric cosine-law comparison inequality for Riemannian optimization

On a complete Riemannian manifold of sectional curvature bounded below by $\kappa \le 0$, the squared opposite side of a geodesic triangle obeys a distorted Euclidean law of cosines with curvature penalty factor $\zeta(\sqrt{|\kappa|}\, a) = \sqrt{|\kappa|}\, a \coth(\sqrt{|\kappa|}\, a)$, where $a$ is one of the two sides enclosing the angle.

Let $(M, g)$ be a connected complete Riemannian manifold whose sectional curvature is uniformly bounded below by $\kappa \le 0$ (for example, a Hadamard manifold of bounded negative curvature $\kappa \le K \le 0$, such as $\mathbb{H}^n$ with $\kappa = -1$). Consider a minimizing geodesic triangle in $M$ with side lengths $a, b, c \ge 0$ and angle $\gamma \in [0, \pi]$ between the sides of lengths $a$ and $b$. Define the curvature distortion function $\zeta \colon [0, +\infty) \to \mathbb{R}$ by $\zeta(0) = 1$ and

$$\zeta(\tau) = \frac{\tau}{\tanh \tau} = \tau \coth \tau \qquad (\tau > 0).$$

Then the opposite side length $c$ satisfies the *Riemannian cosine-law comparison inequality*

$$c^2 \le a^2 + \zeta\bigl(\sqrt{|\kappa|}\, a\bigr)\, b^2 - 2 a b \cos\gamma$$

(for $\kappa = 0$, $\zeta(0) = 1$, recovering the Euclidean law of cosines; for $\kappa < 0$, the inequality follows from [Toponogov's triangle comparison theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/toponogov-comparison-theorem.md) and the [hyperbolic first law of cosines](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/angles-and-trigonometry/law-cos.md)).

## Depends on

- [Sectional curvature bounded below](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature-ge.md)
- [Geodesically convex sets, geodesically convex functions, and Riemannian L-smoothness](geodesic-convexity-and-smoothness.md)

## Proof depends on

- [Toponogov's triangle comparison theorem](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/sphere-theorem/comparison-geometry/toponogov-comparison-theorem.md)
- [First law of cosines](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/angles-and-trigonometry/law-cos.md)
- [The hyperboloid is a geodesic metric space](../../../../Geometry/metric-geometry/hyperbolic-geometry/hyperbolic-space/geodesic-lines-and-tangents/is-geodesic-space.md)

## Sources

- H. Zhang and S. Sra, [First-order methods for geodesically convex optimization](https://proceedings.mlr.press/v49/zhang16b.html), *Proceedings of the 29th Annual Conference on Learning Theory (COLT 2016)*, PMLR 49, 2016, 1617–1638, Lemma 5.
