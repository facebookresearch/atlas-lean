# Measurability of vertical section measures

Let $X$ and $Y$ be measurable spaces, and let $\nu$ be an s-finite measure on $Y$, that is, a countable sum of finite measures. For a set $E$ in the product σ-algebra on $X\times Y$, the function $x\mapsto\nu(\{y:(x,y)\in E\})$ is measurable from $X$ into $[0,\infty]$ with its Borel σ-algebra.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §5A, 5.20(a), p. 124, for σ-finite factors; the Mathlib version uses no measure on $X$.
- [Mathlib, `measurable_measure_prodMk_left`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Prod.lean#L97-L101).
