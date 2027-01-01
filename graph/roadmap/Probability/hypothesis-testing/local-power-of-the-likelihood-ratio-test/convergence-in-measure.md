# Convergence in measure and in probability

Let $\mu$ be a measure on a measurable space $\Omega$, and let $E$ carry a function $d:E\times E\to[0,\infty]$. No metric axioms are required. Let $\mathcal F$ be a filter on an index set $I$, and let $f_i,g:\Omega\to E$ for $i\in I$.

The family $f_i$ *converges in $\mu$-measure* to $g$ along $\mathcal F$ if for every $\varepsilon\in(0,\infty]$,

$$\mu^*\{\omega:d(f_i(\omega),g(\omega))\ge\varepsilon\}\longrightarrow 0\quad\text{along }\mathcal F.$$

Here $\mu^*$ denotes the outer measure of $\mu$; the functions need not be measurable. For a probability measure and real random variables with $d(x,y)=|x-y|$, this is *convergence in probability*, written $f_i\xrightarrow{\mathrm p}g$.

## Sources

- Mathlib, [`MeasureTheory.TendstoInMeasure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean#L57-L59), with [`EDist`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/EMetricSpace/Defs.lean#L53-L55) and [`MeasureTheory.Measure`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/MeasureSpaceDef.lean#L77).
