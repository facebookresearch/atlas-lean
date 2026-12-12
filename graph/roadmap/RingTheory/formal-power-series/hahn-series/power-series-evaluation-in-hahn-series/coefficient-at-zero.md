# Hahn evaluation preserves the coefficient at exponent zero

Let $R$ be a commutative ring with identity and $\Gamma$ a linearly ordered cancellative commutative additive monoid whose order is invariant under translation. For every $x\in R[[t^\Gamma]]$ and every $f=\sum_{n\geq0}a_nX^n\in R[[X]]$,

$$[t^0]E_x(f)=a_0.$$

Here $[t^0]$ extracts the coefficient at the neutral element of $\Gamma$. The input need not be a constant series, and $x$ need not have positive order.

## Related results

- [A coefficient of Hahn evaluation is a finite sum](coefficient-at-an-exponent.md)
- [Hahn evaluation fixes constant series](image-of-a-scalar.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.coeff_heval_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/HEval.lean#L215 "PowerSeries.coeff_heval_zero").
