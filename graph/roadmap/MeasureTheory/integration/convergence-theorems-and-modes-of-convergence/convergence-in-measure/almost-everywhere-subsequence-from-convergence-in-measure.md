# An almost everywhere convergent subsequence from convergence in measure

Let $(S,\mathcal A,\mu)$ be a measure space and let $(E,d)$ be an extended pseudometric space. The distance may be infinite, and distinct points may have distance zero. Let $f_n:S\to E$ for $n\in\mathbb N$ and $g:S\to E$ be functions. No measurability of these functions or finiteness of $\mu$ is assumed. On arbitrary subsets of $S$, $\mu$ denotes the induced outer measure.

Suppose $f_n$ converges in measure to $g$: for every $\varepsilon\in(0,\infty]$,

$$
\mu\{x\in S:d(f_n(x),g(x))\ge\varepsilon\}\longrightarrow 0.
$$

Then there is a strictly increasing map $k:\mathbb N\to\mathbb N$ such that $f_{k(j)}(x)\to g(x)$ as $j\to\infty$ for $\mu$-almost every $x\in S$.

## Sources

- Mathlib, [`MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L270-L315 "MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae"), with [convergence in measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L57-L59 "MeasureTheory.TendstoInMeasure") and [the extended pseudometric](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/Defs.lean#L122-L129 "PseudoEMetricSpace").
