# Only finitely many powers contribute at a given exponent

Let $R$ be a commutative ring with identity and $G$ a linearly ordered additive commutative monoid in which translation preserves and reflects order. Let $h$ be a Hahn series with coefficients in $R$ and exponents in $G$: its nonzero coefficients have well-ordered support. Suppose its least nonzero exponent is strictly positive, assigning the zero series order $+\infty$.

For each fixed $g\in G$, the set of natural numbers $n$ for which the coefficient of $T^g$ in $h^n$ is nonzero is finite. Here $n=0$ is included, with $h^0=1$. The finite set may depend on $g$; no uniform bound on $n$ is asserted.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.pow_finite_co_support](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L693 "HahnSeries.SummableFamily.pow_finite_co_support").
