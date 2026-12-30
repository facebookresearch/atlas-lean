# Lebesgue measure of a preimage under scaling

Let $m^*$ be Lebesgue outer measure on the real line. For every nonzero real number $a$ and every subset $S\subseteq\mathbb R$,

$$
m^*\bigl(\{x\in\mathbb R:ax\in S\}\bigr)=\frac{1}{|a|}\,m^*(S).
$$

The multiplier may be negative. The equality is in $[0,\infty]$ and does not require $S$ to be measurable.

## Sources

- [Mathlib, `Real.volume_preimage_mul_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Lebesgue/Basic.lean#L326-L331).
