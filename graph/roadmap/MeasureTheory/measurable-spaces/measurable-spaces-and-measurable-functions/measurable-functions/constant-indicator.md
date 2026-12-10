# Measurability of a constant indicator

Let $X,Y$ be measurable spaces. Suppose $Y$ has a distinguished element $0$ and every singleton in $Y$ is measurable. Fix $b\in Y$ with $b\ne0$. For a subset $S\subseteq X$, the map that equals $b$ on $S$ and $0$ on its complement is measurable if and only if $S$ is measurable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2B, Example 2.38, p. 31, for the real values zero and one; the measurable codomain and nonzero value are generalized in Mathlib.
- [Mathlib, `measurable_indicator_const_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/MeasurableSpace/Basic.lean#L335-L343).
