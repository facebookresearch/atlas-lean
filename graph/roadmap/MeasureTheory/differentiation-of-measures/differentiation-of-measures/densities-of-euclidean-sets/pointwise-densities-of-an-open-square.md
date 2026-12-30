# Pointwise densities of an open square

Let $Q=(-1,1)\times(-1,1)$ in the Euclidean plane, and let $V=\{(\pm1,\pm1)\}$ be its four vertices, with the signs chosen independently. For every $x\in\mathbb R^2$, the area fraction of $Q$ in the open disk $B(x,r)$ has the limit

$$
\lim_{r\downarrow0}\frac{|Q\cap B(x,r)|}{|B(x,r)|}=
\begin{cases}
1 & x\in Q,\\
1/2 & x\in\partial Q\setminus V,\\
1/4 & x\in V,\\
0 & x\notin\overline Q.
\end{cases}
$$

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [The Euclidean plane](../../../../Analysis/potential-theory/harmonic-extension-to-a-half-space/r2.md)
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Proof depends on

- [Area of an open disk](area-of-an-open-disk.md) for the denominator at positive radii.
- [A thickening of a compact set stays inside an open set containing it](../../../../Topology/metric-spaces/compact-set-thickening-in-an-open-set.md) for a singleton $\{x\}$ in either $Q$ or $\mathbb R^2\setminus\overline Q$.
- [Transporting volume from vectors to points](../../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/transporting-volume-to-an-affine-space.md) at the origin of the plane.
- [An isometry preserves the measure of every image](../../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/measure-of-an-isometric-image.md) for reflections in the horizontal and vertical lines through $x$.
- [A convex frontier is Haar-null](../../../lebesgue-measure/null-sets/null-boundaries-of-convex-sets/a-convex-frontier-is-haar-null.md) and [monotonicity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-mono.md) for the omitted diameters.
- [Borel σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md) and [finite additivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md) for the disjoint open half-disks or quarter-disks.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, Example 2.37(2), p. 54](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=57) (four-case limit).
- Juha Kinnunen, *Real Analysis*, Aalto University, PDF of 2 April 2026, [Chapter 2, p. 33](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36) (open balls and Lebesgue measure) and [§2.5, Example 2.37(2), p. 54](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=57) (square and four cases). The example states the limits without proof. The four area fractions are derived here.
