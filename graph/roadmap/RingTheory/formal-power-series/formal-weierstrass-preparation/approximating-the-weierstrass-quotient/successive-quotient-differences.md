# Precision of successive quotient corrections

Let $I$ be an ideal of a commutative unital ring $A$, and let $g\in A[[X]]$ be a Weierstrass divisor at $I$: its coefficient at the first index surviving modulo $I$ is a unit, using index zero if no coefficient survives. For every dividend $f$, take the quotient approximants $q_k$ from the shifted-residual iteration.

For every pair of nonnegative integers $k,i$,

$$[X^i](q_{k+1}-q_k)\in I^k.$$

Unlike the estimate for the residual, this one applies to **every** coefficient index, including the indices below the remainder cutoff. It compares two finite steps without assuming that a quotient limit exists.

## Related results

- [Correcting an approximate quotient with the shifted divisor](quotient-iteration.md)
- [Precision of the residual above the remainder cutoff](residual-above-the-cutoff.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassDivisorAt.coeff_seq_succ_sub_seq_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L253 "PowerSeries.IsWeierstrassDivisorAt.coeff_seq_succ_sub_seq_mem").
