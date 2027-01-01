# The coefficientwise limit agrees with each quotient approximant

Let $A$ be a commutative unital ring, $I$ an ideal, and assume $I$-adic precompleteness: a sequence in $A$ compatible modulo the successive powers of $I$ has a limit with those residues. Suppose $g\in A[[X]]$ is a Weierstrass divisor at $I$. For $f\in A[[X]]$, let $q_k$ be [the quotient approximants](quotient-iteration.md) and let $q$ be the series formed by choosing such a limit for each sequence of coefficients $([X^i]q_k)_k$.

Then for all $k,i\geq0$,

$$[X^i](q-q_k)\in I^k.$$

This asserts agreement with the chosen limit to the stated precision. It does not assume separation or claim that a coefficient is uniquely determined by all its residues in a nonseparated ring.

## Related results

- [Correcting an approximate quotient with the shifted divisor](quotient-iteration.md)
- [The unit coefficient that permits Weierstrass division](divisor-test.md)
- [Precision of successive quotient corrections](successive-quotient-differences.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassDivisorAt.coeff_div_sub_seq_mem](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L286 "PowerSeries.IsWeierstrassDivisorAt.coeff_div_sub_seq_mem").
