# Signed geodesic curvature on an oriented surface

Let $\gamma:[a,b]\to S$ be a smooth arc on an oriented smooth embedded surface in Euclidean three-space, parametrised by increasing arc length. Write $T=\gamma'$ and let $n$ be the chosen unit normal. Its **signed geodesic curvature** is

$$k_g(s)=\langle T'(s),J_{\gamma(s)}T(s)\rangle,\qquad J_{\gamma(s)}T=n(\gamma(s))\times T.$$

Take derivatives on the smooth arc, using its one-sided values at an end, or equivalently a smooth extension there. Since $T$ has constant length one, its acceleration has no component along $T$. The component along $JT$ measures turning within the tangent plane; the other component is normal to the surface. In particular bending in space need not give nonzero geodesic curvature.

## Depends on

- [Oriented tangent plane and positive quarter-turn](../orientation-of-an-embedded-surface.md)
- [Velocity of a space curve](../../plane-and-space-curves/f-ry-milnor-theorem/velocity.md)
- [Acceleration of a space curve](../../plane-and-space-curves/f-ry-milnor-theorem/acceleration.md)

## Sources

- Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, [v7, §11A, p. 98](https://arxiv.org/pdf/2012.11814v7#page=98).
- Tau Ceti, [Riemannian surfaces: orientation and corner conventions](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/Surfaces/README.md#L93-L118).
