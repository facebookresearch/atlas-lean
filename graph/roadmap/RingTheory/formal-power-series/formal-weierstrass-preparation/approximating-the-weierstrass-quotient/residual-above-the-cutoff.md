# Precision of the residual above the remainder cutoff

Let $A$ be a commutative unital ring, $I$ an ideal, and $g$ a Weierstrass divisor at $I$. Write $d$ for the first index at which $g$ is nonzero modulo $I$, with $d=0$ for zero reduction; the coefficient $g_d$ is a unit. For $f\in A[[X]]$, let $q_k$ be the quotient approximant after $k$ corrections, starting from $q_0=0$.

For all $k\geq0$ and all $i\geq d$,

$$[X^i](f-gq_k)\in I^k.$$

Thus modulo $I^k$ the residual has no terms of degree at least $d$. The lower coefficients are **not** required to belong to $I^k$: they are the degrees available for a remainder. The estimate is coefficientwise and needs no completeness assumption.

## Related results

- [Correcting an approximate quotient with the shifted divisor](quotient-iteration.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassDivisorAt.coeff_seq_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L224 "PowerSeries.IsWeierstrassDivisorAt.coeff_seq_mem").
