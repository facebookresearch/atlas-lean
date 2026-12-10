# Integral against a point mass

Let $X$ carry a σ-algebra, let $a\in X$, and let $f:X\to[0,\infty]$ be measurable. For the Dirac measure $\delta_a$ that assigns mass one to a measurable set containing $a$ and zero to any other measurable set, $\int_X f\,d\delta_a=f(a)$. No hypothesis on measurability of the singleton $\{a\}$ is required.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §3A, Exercise 2, p. 84.
- [Mathlib, `MeasureTheory.lintegral_dirac'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Countable.lean#L63-L64).
