# Support cardinality of a natural power

Let $\Gamma$ be a partially ordered commutative additive monoid in which every translation preserves and reflects the order. Let $R$ be a unital semiring, not necessarily commutative, and let $f$ be a Hahn series with coefficients in $R$ and exponents in $\Gamma$. Write $s(f)$ for the cardinality of the set of exponents with nonzero coefficient in a Hahn series $f$. For every natural number $n$,

$$s(f^n)\le s(f)^n.$$

The right side uses cardinal exponentiation. The bound includes $n=0$, with $f^0=1$ in the series semiring and cardinal $0^0=1$ if the support is empty.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.cardSupp_pow_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Cardinal.lean#L107 "HahnSeries.cardSupp_pow_le").
