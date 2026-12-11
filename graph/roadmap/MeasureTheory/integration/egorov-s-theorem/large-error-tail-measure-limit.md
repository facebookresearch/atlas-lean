# Decay of the measure of large-error tails

Let $\mu$ be a measure on $X$ and let $S$ be measurable for its completion, with $\mu(S)<\infty$. Let $I$ be a countable partially ordered set with binary least upper bounds. Let $f_i:X\to Y$ ($i\in I$) and $g:X\to Y$ be maps into an extended pseudometric space $(Y,d)$. For $n\in\mathbb N$ put $r_n=1/n$ if $n>0$ and $r_0=\infty$. For $j\in I$, write $B_{n,j}=\{x\in X:\exists k\in I,\ k\ge j,\ d(f_k(x),g(x))>r_n\}$. Suppose each error map $x\mapsto d(f_i(x),g(x))$ agrees $\mu$-almost everywhere with a measurable map into the Borel extended nonnegative reals. For $\mu$-almost every $x$, assume $x\in S$ implies $f_i(x)\to g(x)$ along the upper tails of $I$. For every $n$, $\mu(S\cap B_{n,j})$ tends to zero as $j$ tends along that same upper-tail filter; here $\mu$ evaluates sets by its associated outer measure.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §2E, proof of 2.85, between (2.86) and (2.87), p. 64, for the increasing good tails in a finite measure space. The completion-measurable finite region and strict large-error tails are from Mathlib.
- [Mathlib, `MeasureTheory.Egorov.measure_notConvergentSeq_tendsto_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/Egorov.lean#L82-L85).
