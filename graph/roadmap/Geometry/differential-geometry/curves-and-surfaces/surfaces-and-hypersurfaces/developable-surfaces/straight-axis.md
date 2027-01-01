# Bending the plane with one axis kept straight

Let $F$ be a smooth bijection of the entire Euclidean plane onto a smooth embedded surface in three-space, preserving lengths of curves. Assume one complete coordinate axis maps isometrically onto a straight line. Choose the origin, the sense of height and rigid coordinates so that $F(0,v)=(0,0,v)$. The length of a path in the sheet is preserved; the chord joining its ends in space can be shorter.

## Expansion

- The height argument requires anchors arbitrarily far in both directions along the straight axis. A finite straight segment does not supply those anchors.
- Show that the transverse section $c:\mathbb R\to\mathbb R^2$ is a smooth embedding (a smooth immersion that is a homeomorphism onto its image) with $\lVert c'(u)\rVert=1$ at every $u\in\mathbb R$. Conversely, for every such $c$, show that $(u,v)\mapsto(c(u),v)$ is a smooth bijection onto an embedded surface and preserves curve lengths because its two coordinate velocities are orthonormal.
- Show that the entire parabola admits a bijective arclength parametrization on $\mathbb R$, so its cylinder gives a bijective bending rather than a periodic wrapping. Show that the cylinder is intrinsically isometric to the plane but not congruent to it: the ruling direction has zero principal curvature, while the transverse principal curvature is nonzero at the vertex of the parabolic section.

## Depends on

- [Length as the integral of speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on


- [Straight segments and a test for flatness](ruled-patches.md)
- [Metric in local coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [A curve-length-preserving map does not stretch chords](length-preserving-chord-bound.md)
- [A whole straight axis fixes the height](whole-axis-height-preservation.md)
- [Vertical fibers map onto whole vertical lines](vertical-fibers-are-whole-lines.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=161), v7, §18G, pp. 160–161, Exercise 18.15 and its semisolution p. 204 (two distant points on a whole straight axis); §14A, p. 118 (the plane and a parabolic cylinder).
