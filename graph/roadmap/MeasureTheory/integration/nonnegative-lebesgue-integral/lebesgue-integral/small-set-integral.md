# Lower integral on sets of small measure

Let $f:X\to[0,\infty]$ on a measure space $(X,\mathcal S,\mu)$ have finite lower integral. For each $\varepsilon\in(0,\infty]$ there exists $\delta\in(0,\infty]$ such that every subset $B\subseteq X$ with $\mu(B)<\delta$ satisfies $\int_B f\,d\mu<\varepsilon$. Here $\mu(B)$ uses the outer measure on arbitrary sets, and the integral is the lower integral for the restriction of $\mu$ to $B$. Neither $f$ nor $B$ is assumed measurable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §3B, result 3.28, p. 90, for measurable functions and sets and positive real tolerances; the lower-integral formulation is covered by Mathlib.
- [Mathlib, `MeasureTheory.exists_pos_setLIntegral_lt_of_measure_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Basic.lean#L375-L378).
