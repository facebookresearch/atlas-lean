# Positive volume of Euclidean open balls

**Lemma (Kinnunen, §2.5, Remark 2.38(1), p. 54).** Let $n\ge 1$, $x\in\mathbb R^n$, and $r>0$. If $B(x,r)$ is the open Euclidean ball centered at $x$ with radius $r$ and $|\cdot|$ denotes Lebesgue measure, then

$$
|B(x,r)|>0.
$$

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, Remark 2.38(1), p. 54](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=57) (positivity for $r>0$); [§2.5, Remark 2.38(2), p. 55](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=58) (use in the positive-measure criterion).
- The mathlib Community, *mathlib4*, [`Metric.measure_ball_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L211-L212), for any measure [positive on nonempty open sets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L37-L39); [Lebesgue measure on Euclidean space is an additive Haar measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Haar/OfBasis.lean#L314-L316), so it is one.
