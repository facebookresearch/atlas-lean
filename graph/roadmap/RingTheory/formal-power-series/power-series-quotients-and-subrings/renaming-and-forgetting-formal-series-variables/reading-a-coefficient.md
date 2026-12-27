# Reading a coefficient after setting outside variables to zero

Let $R$ be a commutative semiring, let $e:S\hookrightarrow T$ be injective, and let $P$ be a formal power series in the variables $Y_t$ for $t\in T$. For a finitely supported exponent $a:S\to\mathbb N$, write $\widetilde a:T\to\mathbb N$ for its extension along $e$: it is $a(s)$ at $e(s)$ and zero outside $e(S)$. Then

$$[X^a]\pi_e(P)=[Y^{\widetilde a}]P,$$

where $\pi_e$ sets the outside variables to zero. This coefficient is read from one monomial of $P$; terms containing an outside variable do not contribute.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MvPowerSeries.coeff_killCompl](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPowerSeries/Rename.lean#L247 "MvPowerSeries.coeff_killCompl").
