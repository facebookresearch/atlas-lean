# Measurability of horizontal section measures

Let $X,Y$ be measurable spaces and let $\mu$ on $X$ be s-finite (a countable sum of finite measures). If $E$ is measurable for the product σ-algebra, the function $y\mapsto\mu(\{x:(x,y)\in E\})$ is measurable from $Y$ into the extended nonnegative reals with their Borel σ-algebra.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §5A, 5.20(b), p. 124, for σ-finite factors; the Mathlib version uses no measure on $Y$.
- [Mathlib, `measurable_measure_prodMk_right`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L103-L107).
