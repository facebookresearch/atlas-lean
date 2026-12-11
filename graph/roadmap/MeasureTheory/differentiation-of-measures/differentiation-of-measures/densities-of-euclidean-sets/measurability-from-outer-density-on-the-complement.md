# Measurability from outer density on the complement

Let $A$ be any subset of $\mathbb R^n$, $n\ge1$. Use Lebesgue outer measure $m^*$ so that the numerator below is defined even without measurability of $A$. Then $A$ is Lebesgue measurable if and only if

$$
\lim_{r\downarrow0}\frac{m^*(A\cap B(x,r))}{|B(x,r)|}=0
\qquad\text{for almost every }x\in\mathbb R^n\setminus A.
$$

Here the balls are open, $|B(x,r)|$ is their Lebesgue volume, and the exceptional points in the complement form an outer-null set.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Metric outer measure](../../../geometric-measure-theory/hausdorff-measure/metric-outer-measure/is-metric.md)
- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)

## Expansion

Supply a proof of the outer-density criterion for measurability stated in Kinnunen, §2.5, Remark 2.38(5), p. 56.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, Remark 2.38(5), p. 56](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=59) (equivalence, proof referred elsewhere); [§1.1, Example 1.3, p. 2](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=5) (Lebesgue outer measure for arbitrary subsets).
