# Anosov diffeomorphism of a compact connected manifold

Let $M$ be a [compact](../../../Topology/topological-spaces/compact-space.md) connected manifold with a Riemannian metric, and let $f:M\to M$ be a $C^{1+\alpha}$ diffeomorphism, meaning that its first derivative is Hölder continuous with exponent $\alpha>0$. Write $T_xM$ for the tangent space at $x$, $TM$ for the tangent bundle, $D_xf$ for the derivative, and $\|\cdot\|$ for the norm given by the metric.

The diffeomorphism $f$ is **Anosov** if there are continuous subbundles $E^s,E^u$ of $TM$ and constants $C>0$ and $\theta>1$ with the following properties.

1. At every $x\in M$, the tangent space is the direct sum

$$
T_xM=E_x^s\oplus E_x^u.
$$

2. The splitting is derivative-invariant:

$$
D_xf(E_x^s)=E_{f(x)}^s,\qquad D_xf(E_x^u)=E_{f(x)}^u.
$$

3. For every $x\in M$, every integer $n\ge0$, every $v\in E_x^s$, and every $w\in E_x^u$,

$$
\|D_x(f^n)v\|\le C\theta^{-n}\|v\|,
\qquad
\|D_x(f^{-n})w\|\le C\theta^{-n}\|w\|.
$$

Here $f^n$ and $f^{-n}$ are the iterates of $f$ and its inverse, respectively, and $f^0$ is the identity. The vector quantifiers include the zero vector, and the time quantifier includes $n=0$.

## Depends on

- [Compact space](../../../Topology/topological-spaces/compact-space.md)
- [Smooth manifolds and the order of differentiability](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Tangent space at a point](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-structures/smooth-manifold/tangent-space-at-a-point.md)
- [The tangent bundle is a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/tangent-bundles/tangent-bundle-is-a-vector-bundle.md)
- [Cⁿ Riemannian metric on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-vector-bundles/cn-riemannian-metric-on-a-vector-bundle.md): the metric on $TM$.
- [Diffeomorphism of class C^n](../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md): the case $n=1$, before the Hölder condition.
- [The derivative of a map at a point](../../../Geometry/differential-geometry/differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Is Cont MDiff Subbundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/smooth-sections-and-local-frames/is-cont-mdiff-subbundle.md): the case $n=0$ is a continuous subbundle.

## Proof depends on

None.

## Sources

- D. Ruelle, "Smooth dynamics and new theoretical ideas in nonequilibrium statistical mechanics", *Journal of Statistical Physics* 95 (1999), 393–468, [doi:10.1023/A:1004593915069](https://doi.org/10.1023/A:1004593915069); arXiv copy [chao-dyn/9812032v1](https://arxiv.org/abs/chao-dyn/9812032v1), Chapter 2, Section 2, equation (8), for the continuous invariant splitting and uniform hyperbolicity.
- G. Gallavotti and E. G. D. Cohen, "Dynamical ensembles in stationary states", *Journal of Statistical Physics* 80 (1995), 931–970, [doi:10.1007/BF02179860](https://doi.org/10.1007/BF02179860); arXiv copy [chao-dyn/9501015v1](https://arxiv.org/abs/chao-dyn/9501015v1), Section 2, the Anosov-system paragraph, for contraction of infinitesimal vectors by a factor.
