# Integral against counting measure

Let $X$ be a measurable space and let $f:X\to[0,\infty]$ be measurable. For counting measure $\nu$ on $X$, one has $\int_X f\,d\nu=\sum_{x\in X}f(x)$. The sum means the supremum of the sums over finite subsets of $X$, whether or not $X$ is countable.

## Sources

- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
- [Mathlib, `MeasureTheory.lintegral_count'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean#L85-L88).
