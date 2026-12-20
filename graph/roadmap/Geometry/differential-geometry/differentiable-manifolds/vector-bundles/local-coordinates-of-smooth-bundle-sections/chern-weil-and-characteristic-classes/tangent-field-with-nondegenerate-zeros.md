# A tangent field with finitely many nondegenerate zeros

Let $(M,g)$ be a compact smooth Riemannian manifold without boundary of dimension $n\ge 1$. There exists a smooth tangent field $V$ on $M$ whose zero set is finite and whose zeros are all nondegenerate.

More precisely, one may choose a smooth Morse function $f:M\to\mathbb R$ and take $V=\operatorname{grad}_g f$, defined by $g(V,\cdot)=df$. Its zeros are the critical points of $f$. At each such point $p$, in geodesic normal coordinates $x^1,\ldots,x^n$ from an orthonormal basis of $T_pM$, the matrix of derivatives of the components of $V$ is

$$
\left(\frac{\partial V^i}{\partial x^j}(p)\right)_{i,j=1}^n
=\left(\frac{\partial^2 f}{\partial x^i\partial x^j}(p)\right)_{i,j=1}^n.
$$

This matrix is invertible, which is the nondegeneracy condition at a zero of the field.

## Depends on

- [Closed manifold](../../../../../../Topology/manifolds-geometric-topology/closed-topological-manifold.md)
- [Tangent bundle](../../tangent-bundles/tangent-bundle-is-a-vector-bundle.md)
- [Smooth sections](../../smooth-sections-and-local-frames/smooth-section-of-a-vector-bundle/cn-section-of-a-fibre-bundle.md)
- [Smooth metric on the tangent bundle](../../smooth-vector-bundles/cn-riemannian-metric-on-a-vector-bundle.md)
- [Morse function](../../../differential-topology/morse-theory/is-morse-function.md)
- [Riemannian gradient](../../../riemannian-geometry/riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Normal coordinates](../../../riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/normal-coordinates/differential-at-zero.md)
- [Derivative in Euclidean coordinates](../../../derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-manifold-derivative-between-normed-spaces.md)

## Proof depends on

- [Existence of Morse functions](../../../differential-topology/morse-theory/morse-function-exists.md)
- [Pairing the gradient with a tangent vector](../../../riemannian-geometry/riemannian-gradient-and-hessian/inner-riemannian-gradient.md)
- [Covariant Hessian](../../../riemannian-geometry/riemannian-gradient-and-hessian/hessian.md)
- [Inverse function theorem](../../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Expansion

Separate the finiteness of the critical set on a compact manifold from the identification of the linearization of the gradient at a critical point with the Hessian.

## Sources

- Joa Weber, [*The Morse-Witten complex via dynamical systems*](https://arxiv.org/abs/math/0411465v2), arXiv:math/0411465v2 (2005), §1, p. 2, §2.1, Lemma 2.1, Definition 2.2, Corollary 2.3 and Theorem 2.4, pp. 5–6, and §2.2, pp. 7–8, gradient and linearization before Lemma 2.5. Journal reference on arXiv: Expo. Math. 24 (2006), 127–159.
- Liviu I. Nicolaescu, [*Lectures on the Geometry of Manifolds*](https://academicweb.nd.edu/~lnicolae/Lectures.pdf), 21 February 2026 version, §7.3, Exercise 7.3.47, p. 295 (definition of a nondegenerate zero).
