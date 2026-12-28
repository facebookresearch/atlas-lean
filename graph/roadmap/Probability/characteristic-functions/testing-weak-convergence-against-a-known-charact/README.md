# Testing weak convergence against a known characteristic function

Let $\mu_n$ be probability measures on a finite-dimensional real inner product space with its Borel sigma-algebra, and let $\mu$ be another such probability measure. The sequence converges weakly to $\mu$ if and only if, at every vector $t$, the characteristic functions of $\mu_n$ converge to the characteristic function of $\mu$ at $t$. Here the characteristic function at $t$ averages the complex exponential of $i$ times the inner product with $t$, where $i^2=-1$.

## Idea

The candidate limit here is already a probability measure. Unlike the existence form of Lévy's theorem, this test need not first identify an unknown pointwise limit as a characteristic function.

## Statements

- [Characteristic functions detect a specified weak limit](characteristic-functions-detect-a-specified-weak.md) (`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_charFun`)
