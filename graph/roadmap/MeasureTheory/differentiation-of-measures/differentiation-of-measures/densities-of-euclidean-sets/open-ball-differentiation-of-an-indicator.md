# Open-ball differentiation of an indicator

**Theorem (Kinnunen, §2.5, opening paragraph, p. 53).** Let $n\ge 1$ and let $A\subseteq\mathbb R^n$ be Lebesgue measurable. Write $|\cdot|$ for Lebesgue measure, $B(x,r)$ for the open Euclidean ball centered at $x$ with radius $r>0$, and $\mathbf{1}_A$ for the function equal to $1$ on $A$ and $0$ elsewhere. For Lebesgue-almost every $x\in\mathbb R^n$,

$$
\lim_{r\downarrow 0}\frac{|A\cap B(x,r)|}{|B(x,r)|}=\mathbf{1}_A(x).
$$

The fraction is the average of $\mathbf{1}_A$ over $B(x,r)$, since its integral over that ball is $|A\cap B(x,r)|$.

## Depends on

- [Carathéodory measurable set](../../../measures/carath-odory-measurability-for-outer-measures/carath-odory-measurable-sets/is-caratheodory.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../lebesgue-differentiation-theorem/ae-tendsto-average.md): use the real indicator and closed balls centered at $x$.
- [Positive volume of Euclidean open balls](positive-volume-of-euclidean-open-balls.md)
- [Measurable outer representative](../../../measures/completion-of-measures-and-null-measurable-sets/measurable-outer-version.md): choose a Borel set $D$ agreeing with $A$ off a null set for Borel volume $\mu$.
- [Haar measure](../../../haar-measure/is-haar-measure.md) and [Haar measure of a dilate](../../../haar-measure/haar-measure-of-a-dilate.md): balls of positive radius have positive finite volume, and doubling a closed ball's radius multiplies its volume by $2^n$.
- [Constant functions are integrable on a finite measure space](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md): on each bounded ball the Borel indicator $\mathbf 1_D$ is bounded by the integrable constant one, hence is locally integrable.
- [Bochner integral](../../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): for a closed ball $K$ of positive radius, `integral_indicator_one` with $\mu$ restricted to $K$ gives $\int_K\mathbf 1_D\,d\mu=\mu(D\cap K)$ in real values. The average divides this by $\mu(K)$.
- [Null spheres for additive Haar measures](../lebesgue-points-of-sobolev-functions/null-spheres-for-additive-haar-measures.md): removing the sphere preserves both volumes. Replacing $D$ by $A$ preserves every intersection volume and the limiting indicator almost everywhere.

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, opening paragraph, p. 53](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=56).
- Mathlib, [`MeasureTheory.setAverage_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Average.lean#L401-L403), [`MeasureTheory.integral_indicator_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/Set.lean#L528-L531) and [`MeasureTheory.measureReal_restrict_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Real.lean#L101-L104) for the real average and the restricted measure.
- Mathlib, [`MeasureTheory.integrableOn_indicator_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegrableOn.lean#L375-L378) and [`MeasureTheory.integrableOn_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntegrableOn.lean#L121-L123) for local integrability; [`Metric.measure_closedBall_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L211-L216), [`MeasureTheory.measure_closedBall_lt_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L365-L367) and [`MeasureTheory.Measure.addHaar_closedBall_mul_of_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/EqHaar.lean#L460-L464) for the volume bounds and scaling.
