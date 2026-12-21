# Constant one obstructs compact-support approximation in the essential-supremum norm

For Lebesgue measure on $\mathbb R^n$, $n\ge1$, the constant function $1$ cannot be approximated in the $L^\infty$ norm by functions of compact support. In particular the continuous functions of compact support are not dense in $L^\infty(\mathbb R^n)$. Here compact support means that the closure of the set where the function is nonzero is compact.

## Depends on

- [Essential supremum of a function](../ess-sup.md)
- [The space $L^p$ of a measure](../../normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the support fits inside a finite ball. Since $n\ge1$, a translated unit ball can be chosen entirely outside it.
- [The Euclidean unit ball has positive volume](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-unit-ellipsoid-pos.md) and [Lebesgue measure under an invertible affine map](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/map-affine-equiv-volume.md): translation preserves this positive volume. On that ball the compactly supported function is zero, so its essential-supremum distance from one is at least one.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§1.6, warning after Theorem 1.57, p. 27](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=30) (the constant-function obstruction); [Definition 1.54, pp. 26–27](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=29) (compact support).
- Kinnunen, [§1.5, Definition 1.40, pp. 21–22](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=24) (essential supremum norm).
