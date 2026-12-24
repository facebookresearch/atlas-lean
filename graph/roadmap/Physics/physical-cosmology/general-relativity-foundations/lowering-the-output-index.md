# Lowering the output index commutes with the Levi-Civita derivative

The Levi-Civita derivative can be taken before or after lowering a tensor's vector output with the metric.

Let $g$ be a smooth Lorentzian metric of signature $(-,+,\ldots,+)$ on a smooth finite-dimensional manifold $M$, with Levi-Civita connection $\nabla$. Let $A$ be a smooth tensor field of type $(1,r)$ for $r\ge 0$. In local coordinates let $I$ stand for the $r$ lower indices in order, possibly none. The induced derivative on $A$ has one positive connection term for the upper index and one negative term for each lower index. Lower the output by $(A^\flat)_{aI}=g_{ae}A^e{}_{I}$, summing over $e$. Then

$$
\nabla_i(A^\flat)_{aI}=g_{ae}\nabla_i A^e{}_{I}.
$$

For the curvature components $R^e{}_{bcd}$ of $R(\partial_c,\partial_d)\partial_b$, this is $\nabla_i R_{abcd}=g_{ae}\nabla_i R^e{}_{bcd}$.

## Depends on

- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)
- [Covariant derivative on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md)
- [Covariant derivative of a covariant tensor field](covariant-derivative-on-lower-indices.md)
- [Curvature expression of a covariant derivative on extensions](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/extend-curvature.md)

## Proof depends on

- [Metric compatibility of the spacetime connection](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md)

## Sources

- Sean M. Carroll, [*Lecture Notes on General Relativity*](https://arxiv.org/pdf/gr-qc/9712019v1#page=66), arXiv:gr-qc/9712019v1, §3, pp. 55 and 57, product and contraction rules; pp. 58–59, (3.13) and the index-lowering rule preceding (3.18); p. 78, (3.76) for curvature.
