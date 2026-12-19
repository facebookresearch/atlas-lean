# The degree of a truncation is less than the cutoff

Let $R$ be a semiring with identity, not necessarily commutative, and let $x$ commute with the coefficients. For $f\in R[[x]]$ and an integer $n\ge0$, let $T_n(f)$ be the polynomial consisting of the terms of $f$ of exponents strictly below $n$. Then $\deg T_n(f)<n$, with the zero polynomial assigned degree $-\infty$. This includes $n=0$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`PowerSeries.degree_trunc_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Trunc.lean#L85-L86).
