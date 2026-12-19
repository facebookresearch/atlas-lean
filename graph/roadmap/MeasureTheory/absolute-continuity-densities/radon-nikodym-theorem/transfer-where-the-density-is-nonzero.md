# Almost-everywhere transfer where the density is nonzero

Let $\mu$ and $\nu$ be σ-finite measures on the same measurable space $X$. Write $h:X\to[0,\infty]$ for the Radon–Nikodym derivative of the absolutely continuous part of $\mu$ with respect to $\nu$ in the Lebesgue decomposition of $\mu$ relative to $\nu$. No absolute continuity of $\mu$ itself is assumed.

Let $P$ be any property on $X$. If $P(x)$ holds for $\mu$-almost every $x$, then for $\nu$-almost every $x$ one has

$$
h(x)\ne 0\quad\Longrightarrow\quad P(x).
$$

## Sources

- [Mathlib, `MeasureTheory.Measure.ae_rnDeriv_ne_zero_imp_of_ae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/RadonNikodym.lean#L303-L315).
- [Mathlib, `MeasureTheory.Measure.rnDeriv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Decomposition/Lebesgue.lean#L76-L81).
