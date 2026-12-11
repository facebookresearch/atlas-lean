# Concentration of a finite lower integral

Let $\mu$ be a measure on a measurable space $X$, and suppose $f:X\to[0,\infty]$ has finite lower integral. For each $\varepsilon\in(0,\infty]$ some measurable $E\subseteq X$ has $\mu(E)<\infty$ and $\int_{X\setminus E} f\,d\mu<\varepsilon$, where the integral is the lower integral on the complement. There is no measurability assumption on $f$.

## Sources

- See also Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, https://measure.axler.net/.
- [Mathlib, `MeasureTheory.exists_setLIntegral_compl_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Lebesgue/Sub.lean#L157-L164).
