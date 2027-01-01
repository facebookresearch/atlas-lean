# Zero outer density off a set implies measurability

Let $n\ge 1$ be an integer, $A\subseteq\mathbb R^n$ an arbitrary set and $m^*$ Lebesgue outer measure. Suppose

$$
\lim_{r\downarrow0}\frac{m^*(A\cap B(x,r))}{|B(x,r)|}=0
\qquad\text{for almost every }x\in\mathbb R^n\setminus A.
$$

Here $B(x,r)$ is the open Euclidean ball of radius $r>0$, $|B(x,r)|$ is its Lebesgue volume, and the exceptional points in the complement form an outer-null set. Then $A$ is Lebesgue measurable.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md)
- [Almost everywhere](../../../measures/measures-and-countable-additivity/measures/ae.md)
- [Density point of a Euclidean set](density-point-of-a-euclidean-set.md)

## Proof depends on

- [A measurable envelope preserving intersection measures](measurable-envelope-preserving-intersection-measures.md)
- [Open-ball differentiation of an indicator](open-ball-differentiation-of-an-indicator.md)
- [Uniqueness of a Hausdorff limit](../../../../Analysis/sequences-and-series/limits-of-real-sequences/unique-limit.md)
- [Countable subadditivity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Monotonicity of a measure](../../../measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Completeness after completion](../../../measures/completion-of-measures-and-null-measurable-sets/completed-measure-is-complete.md)

## Expansion

Separate the equality of all open-ball fractions for a set and its measurable envelope $H$ from the outer-null estimate for $H\setminus A$. The latter must use both exceptional sets without assuming that $H\setminus A$ is measurable. Record the final passage to the completed Lebesgue measure.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026 (PDF of 2 April 2026), [§2.5, Remark 2.38(5), p. 56](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=59) (the reverse implication of the stated equivalence, with proof referred elsewhere), [§1.1, Example 1.3, p. 2](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=5) (outer measure on arbitrary sets), and [§2.1, p. 33](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36) (open balls).
