# Choosing the sigma-finite part relative to a second measure

Let $\mu$ and $\nu$ be measures on a measurable space $X$. Mathlib chooses a measurable set $S$ such that $\mu$ restricted to $S$ is sigma-finite (the space is covered by countably many sets of finite restricted mass), and every subset $T$ of $X\setminus S$ with $\nu(T)\ne0$ has $\mu(T)=\infty$. If no such set exists, the construction returns the empty set. The subset $T$ need not be measurable.

Source: Mathlib, [`MeasureTheory.Measure.sigmaFiniteSetWRT`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Exhaustion.lean#L66 "MeasureTheory.Measure.sigmaFiniteSetWRT").
