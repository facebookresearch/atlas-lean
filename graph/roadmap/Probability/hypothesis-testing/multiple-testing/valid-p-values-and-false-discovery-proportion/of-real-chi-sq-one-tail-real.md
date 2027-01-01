# The real and extended-real χ²₁ tails agree

For every real `c`, the [real-valued `χ²₁` tail](chi-sq-one-tail-real.md) `G(c)`, read back as an
extended nonnegative real number, is the [`χ²₁` tail](../../../../Biology/statistical-genetics/association-tests/genomic-control/chi-sq-one-tail.md) `P(χ²₁ > c) ∈ [0, ∞]`
itself. Nothing is lost in passing to real numbers, because the tail is finite.

## Remarks

In general, for any extended nonnegative real number $a \in [0, \infty]$ with $a \ne \infty$, converting the real value of $a$ back to $[0, \infty]$ yields $a$.

## Sources

- Mathlib, [`ENNReal.ofReal_toReal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/ENNReal/Basic.lean#L249 "ENNReal.ofReal_toReal"), for the remark.
