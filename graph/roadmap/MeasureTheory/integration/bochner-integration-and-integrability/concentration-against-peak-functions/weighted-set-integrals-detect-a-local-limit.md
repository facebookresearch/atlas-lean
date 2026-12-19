# Weighted set integrals detect a local limit

Let $μ$ be a Borel measure on a topological space, $S$ measurable, and $T⊆S$ a measurable finite-mass neighbourhood of $x₀$ relative to $S$. Along a filter, let the real functions $φ_i$ eventually be nonnegative on $S$ and eventually almost everywhere strongly measurable for $μ$ restricted to $S$. Suppose they tend uniformly to zero on $S$ outside each open neighbourhood of $x₀$, and their integrals on $T$ tend to one. If a Banach-space-valued $g$ over the reals is integrable on $S$ and tends to $a$ at $x₀$ within $S$, then the integrals over $S$ of $φ_i g$ tend to $a$.

Source: Mathlib, [`tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/PeakFunction.lean#L184 "tendsto_setIntegral_peak_smul_of_integrableOn_of_tendsto").
