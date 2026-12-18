# Recovering an absolutely continuous measure from its derivative

Let $\mu$ and $\nu$ be measures on a measurable space $X$. Suppose $\mu\ll\nu$
and $\mu$ admits a Lebesgue decomposition relative to $\nu$: it is the sum of
a measure singular with respect to $\nu$ and a measure with measurable density
$h:X\to[0,\infty]$ relative to $\nu$. Write $d\mu/d\nu$ for the density in the
chosen decomposition. Then the measure with this density relative to $\nu$ is
$\mu$ itself. In other words, for every measurable $A\subseteq X$,

$$
\mu(A)=\int_A \frac{d\mu}{d\nu}\,d\nu.
$$

## Sources

- Mathlib, [`MeasureTheory.Measure.withDensity_rnDeriv_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean#L58 "MeasureTheory.Measure.withDensity_rnDeriv_eq") (v4.36.0).
