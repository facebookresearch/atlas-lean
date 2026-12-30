# Boundary flux of a tangent field on a surface

Let $M\subset\mathbb R^3$ be a compact smooth embedded surface with smooth, possibly empty boundary. Use the induced area density $dA$ on $M$ and arc length $ds$ on $\partial M$. At each boundary point $p$, let $\mu(p)$ be the outward unit vector in $T_pM$ orthogonal to $T_p\partial M$. No orientation of $M$ is required.

Let $Y:M\to\mathbb R^3$ be smooth up to the boundary with $Y(p)\in T_pM$ everywhere. It need not be tangent to $\partial M$. For any orthonormal basis $e_1,e_2$ of $T_pM$, put $\operatorname{div}_M Y(p)=\sum_{i=1}^2\langle dY_p(e_i),e_i\rangle$. Then

$$
\int_M \operatorname{div}_M Y\,dA=\int_{\partial M}\langle Y,\mu\rangle\,ds.
$$

## Depends on

- [Boundary of a manifold](../../../../differentiable-manifolds/smooth-structures/interior-and-boundary-of-a-manifold/boundary-of-a-manifold.md)
- [Differential of a map in manifold charts](../../../../differentiable-manifolds/derivatives/derivatives-and-tangent-maps-on-manifolds/derivative-of-a-map-between-manifolds/the-derivative-of-a-map-at-a-point.md)
- [Unsigned area on a surface](../../smooth-embedded-surface-patches/unsigned-area.md)
- [Arc length of a smooth boundary curve](../../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Smooth partitions of unity](../../../../differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md)
- [The induced metric in coordinates](../../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [Symmetry of mixed partial derivatives](../../../../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) (for a smooth parametrisation)
- [Logarithmic derivative of a determinant](../../../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/has-deriv-at-log-det-curve.md) (for the derivative of the coordinate area factor)
- [Divergence theorem on a rectangle](../../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-rectangle/the-outward-flux-equals-the-integral-of-the-dive.md) (in a boundary chart one side lies on the boundary)

## Sources

- Brian White, [*Lectures on Minimal Surface Theory*](https://arxiv.org/pdf/1308.3325v4#page=3), IAS/Park City Mathematics Institute lecture notes, 2016 revision, §1, Theorem 1, pp. 3–5, especially the tangent-field case on p. 4 and the flux of the tangential projection on p. 5.
