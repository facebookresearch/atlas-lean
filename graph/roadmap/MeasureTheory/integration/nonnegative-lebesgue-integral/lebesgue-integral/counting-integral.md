# Integral against counting measure

Let $X$ be a measurable space and let $f:X\to[0,\infty]$ be measurable. For counting measure $\nu$ on $X$, one has $\int_X f\,d\nu=\sum_{x\in X}f(x)$. The sum means the supremum of the sums over finite subsets of $X$, whether or not $X$ is countable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §3A, Example 3.6, p. 76, for a sequence of finite nonnegative values on the positive integers; the arbitrary measurable space and extended values are covered by Mathlib.
- [Mathlib, `MeasureTheory.lintegral_count'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean#L85-L88).
