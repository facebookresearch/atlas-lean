# Pointwise quotient of measurable maps

Let $X$ and $Y$ be measurable spaces. Suppose division is a binary operation on $Y$ that is measurable as a map from $Y\times Y$ with the product σ-algebra to $Y$. For measurable $f,g:X\to Y$, the function $x\mapsto f(x)/ g(x)$ is measurable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2B, result 2.46(b), p. 35, for real functions with nowhere-zero denominator; Mathlib assumes a total measurable division operation (on the reals, division by zero returns zero).
- [Mathlib, `Measurable.div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Group/Arithmetic.lean#L268-L271).
