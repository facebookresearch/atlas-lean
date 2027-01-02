# A measurable representative with values in a prescribed set

Let $X$ and $Y$ be measurable spaces, $\mu$ a measure on $X$, and $f:X\to Y$ a function that agrees $\mu$-almost everywhere with a measurable function. Let $S\subseteq Y$ be nonempty. Suppose $f(x)\in S$ for $\mu$-almost every $x$.

Then there is a measurable function $g:X\to Y$ such that $g(x)\in S$ for **every** $x\in X$ and $g=f$ $\mu$-almost everywhere. The set $S$ need not be measurable. The nonemptiness hypothesis applies even when $\mu$ is the zero measure.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [AEMeasurable.exists_ae_eq_range_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/AEMeasurable.lean#L190-L213 "AEMeasurable.exists_ae_eq_range_subset").
