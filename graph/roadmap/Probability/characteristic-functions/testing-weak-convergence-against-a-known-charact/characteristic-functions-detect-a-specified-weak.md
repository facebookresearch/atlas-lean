# Characteristic functions detect a specified weak limit

Let $\mu_n$ be probability measures on a finite-dimensional real inner product space with its Borel sigma-algebra, and let $\mu$ be another such probability measure. The sequence converges weakly to $\mu$ if and only if, at every vector $t$, the characteristic functions of $\mu_n$ converge to the characteristic function of $\mu$ at $t$. Here the characteristic function at $t$ averages the complex exponential of $i$ times the inner product with $t$, where $i^2=-1$.

Source: Mathlib, [`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/LevyConvergence.lean#L213 "MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun").
