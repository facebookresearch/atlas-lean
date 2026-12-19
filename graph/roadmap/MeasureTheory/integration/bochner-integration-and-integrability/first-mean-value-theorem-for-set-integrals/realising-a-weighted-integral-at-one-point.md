# Realising a weighted integral at one point

Let $S$ be a connected measurable subset of a topological space with a measurable structure and measure $μ$. Suppose $f,g$ are real functions, $f$ is continuous on $S$, both $g$ and $fg$ are integrable on $S$, and $g$ is nonnegative almost everywhere for the restriction of $μ$ to $S$. There is a point $c∈S$ such that the integral of $fg$ over $S$ is $f(c)$ times the integral of $g$ there. Connected here includes nonemptiness.

Source: Mathlib, [`exists_eq_const_mul_setIntegral_of_ae_nonneg`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/MeanValue.lean#L38 "exists_eq_const_mul_setIntegral_of_ae_nonneg").
