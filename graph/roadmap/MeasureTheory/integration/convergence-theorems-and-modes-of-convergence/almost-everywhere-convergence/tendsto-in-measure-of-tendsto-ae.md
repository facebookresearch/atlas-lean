# Almost everywhere convergence implies convergence in measure for finite measures

Let $\mu$ be a finite measure on a measurable space $\Omega$, and let $(E,d)$ be an extended pseudometric space. The distance may be infinite, and distinct points may have distance zero. Let $f_n:\Omega\to E$ for $n\in\mathbb N$ and $g:\Omega\to E$ be functions.

Assume that each $f_n$ is $\mu$-almost everywhere strongly measurable: it agrees almost everywhere with a pointwise limit of a sequence of simple functions. Suppose that $f_n(x)\to g(x)$ for $\mu$-almost every $x$. There is no separate measurability assumption on $g$.

Then $f_n$ converges to $g$ in $\mu$-measure. Explicitly, for every $\varepsilon\in(0,\infty]$,

$$
\mu^*\{x\in\Omega:\varepsilon\le d(f_n(x),g(x))\}\longrightarrow 0
\qquad(n\to\infty),
$$

where $\mu^*$ is the outer measure associated with $\mu$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [MeasureTheory.tendstoInMeasure_of_tendsto_ae](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L223-L226) and the [definition of convergence in measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L57-L59).
- At the same revision, [almost everywhere strong measurability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/AEStronglyMeasurable.lean#L67-L69), [strong measurability](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/StronglyMeasurable/Basic.lean#L65-L66) and [extended pseudometric spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/Defs.lean#L122-L128).
