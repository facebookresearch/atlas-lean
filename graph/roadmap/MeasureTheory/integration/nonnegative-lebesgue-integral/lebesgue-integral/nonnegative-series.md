# Integrating a countable sum of nonnegative functions

Let $\mu$ be a measure on $X$ and $I$ a countable index set. If $f_i:X\to[0,\infty]$ agrees $\mu$-almost everywhere with a measurable function for each $i\in I$, then the lower integral of $x\mapsto\sum_{i\in I}f_i(x)$ is $\sum_{i\in I}\int_X f_i\,d\mu$. Both sums are extended nonnegative sums, with the empty sum equal to zero.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §3A, Exercise 10, p. 85, for a sequence of measurable functions; countable index sets and almost-everywhere measurability are covered by Mathlib.
- [Mathlib, `MeasureTheory.lintegral_tsum`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Add.lean#L362-L367).
