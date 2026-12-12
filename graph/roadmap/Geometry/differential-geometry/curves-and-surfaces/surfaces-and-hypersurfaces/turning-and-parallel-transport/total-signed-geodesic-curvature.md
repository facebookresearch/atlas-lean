# Total signed geodesic curvature with corners

Choose a smooth oriented embedded surface $S\subset\mathbb R^3$. Traverse a nonempty finite cyclic chain of unit-speed arcs $\gamma_i:[0,L_i]\to S$ with $L_i>0$, smooth up to their ends and joined at matching points. At the end of arc $i$, let $u_i=\gamma_i'(L_i)$ and $v_i=\gamma_{i+1}'(0)$ be the incoming and outgoing unit tangents, both pointing in the direction of travel. Read $i+1$ cyclically. Require $v_i\ne-u_i$ at every joint.

Let $\delta_i\in(-\pi,\pi)$ be the principal representative of the oriented angle from $u_i$ to $v_i$ in their common tangent plane. Equivalently its cosine is $\langle u_i,v_i\rangle$ and its sine is $\langle J u_i,v_i\rangle$. The **total signed geodesic curvature** is the real number

$$B=\sum_i\int_0^{L_i}k_{g,i}(s)\,ds+\sum_i\delta_i.$$

The last incoming tangent is compared with the first outgoing tangent, even when the chosen starting point is a corner. Cutting a smooth arc introduces a zero jump. At a reversal the two half-turns give the same rotation but opposite real jumps, hence the exclusion. When the curve bounds a domain on its left, a corner of interior angle $\beta\in(0,2\pi)$ contributes $\pi-\beta$, negative at a reflex corner. The definition itself requires neither a domain nor a simple loop.

## Depends on

- [Orientation and positive quarter-turn of the tangent plane](../orientation-of-an-embedded-surface.md)
- [Signed geodesic curvature on each arc](signed-geodesic-curvature.md)
- [Oriented angle from incoming to outgoing tangent](../../../../euclidean-geometry/angles/euclidean-affine-spaces/oriented-angles/oriented-angle-of-vectors.md)
- [Principal real representative of an angle](../../../../euclidean-geometry/angles/euclidean-affine-spaces/principal-real-angle.md)

## Sources

- [Oriented interval integral, definition in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L661-L665).
- Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, [v7, §16D, p. 137](https://arxiv.org/pdf/2012.11814v7#page=137).
- Tau Ceti, [Riemannian surfaces: orientation and corner conventions](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/Surfaces/README.md#L93-L118).
