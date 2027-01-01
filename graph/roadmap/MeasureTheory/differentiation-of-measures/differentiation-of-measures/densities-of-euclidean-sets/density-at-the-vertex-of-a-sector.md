# Density at the vertex of a sector

Identify $\mathbb R^2$ with the complex plane. For $0<\alpha<1$ let

$$
A_\alpha=\{s e^{i\theta}:s>0,\ 0\le\theta\le 2\pi\alpha\}.
$$

The fraction of the open disk $B(0,r)$ covered by $A_\alpha$ tends to the fraction of a full turn swept out by the sector:

$$
\lim_{r\downarrow0}\frac{|A_\alpha\cap B(0,r)|}{|B(0,r)|}=\alpha,
$$

with $|\cdot|$ denoting planar Lebesgue area.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The Euclidean plane](../../../../Analysis/potential-theory/harmonic-extension-to-a-half-space/r2.md)

## Proof depends on

- [Nonnegative polar integration on the complex plane](../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/integration-in-planar-polar-coordinates/nonnegative-polar-integration-on-the-complex-plane.md), for the sector indicator.
- [Outer measure of a Cartesian rectangle](../../../integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md), for products of radial and angular intervals.
- [Area of an open disk in the complex plane](../../../lebesgue-measure/area-of-an-open-disk-in-the-complex-plane.md), for the denominator.

## Expansion

The circular-sector area formula $|A_\alpha\cap B(0,r)|=\pi\alpha r^2$ for $r>0$.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, Example 2.37(3), p. 54](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=57) (angle range, excluded vertex and limiting area fraction).
