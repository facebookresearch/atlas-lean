# Boundary turning and parallel transport

On a smooth oriented surface in three-space, follow a finite closed chain of smooth regular arcs, with no reversal at any joint. Compute its signed turn by integrating geodesic curvature with respect to increasing arc length and adding every signed corner, including the closing one. A parallel tangent vector returns rotated by the negative of this turn, modulo $2\pi$.

## Idea

Compare the travelling tangent with a frame that does not spin within the surface. On an arc the tangent turns relative to this frame; at a corner only the tangent jumps. For example, traverse the diameter of an upper half-disk from left to right and return along its semicircle, with the plane oriented upwards. The arc contributes $\pi$, and the two corners contribute $\pi/2$ each, although a parallel vector never moves. Going round twice still gives identity transport, but doubles the real turn.

## Statements

- [Parallel transport around a loop with corners](parallel-field-around-a-loop.md)
- [Total signed geodesic curvature with corners](total-signed-geodesic-curvature.md)
- [Signed geodesic curvature on an oriented surface](signed-geodesic-curvature.md)
- [Parallel tangent field along a surface path](parallel-tangent-field.md)
- [Parallel transport along a surface path](parallel-transport.md) — the parallel field through each initial vector, which the loop theorem transports.
- [Tangent angle in a parallel frame along a smooth arc](turn-on-a-smooth-arc.md)

## Sources

- Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, [v7, §16D, pp. 137–139](https://arxiv.org/pdf/2012.11814v7#page=137).
- Tau Ceti, [Riemannian surfaces: orientation and corner conventions](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/Surfaces/README.md#L93-L118).
