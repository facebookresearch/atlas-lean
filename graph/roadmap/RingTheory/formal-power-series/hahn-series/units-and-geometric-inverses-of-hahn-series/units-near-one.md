# A positive-order perturbation of one is a unit

Let $x$ be a Hahn series over a commutative ring with identity, with exponents in a linearly ordered additive commutative monoid in which translation preserves and reflects order. If $x-1$ has strictly positive least exponent, then $x$ is a unit in the Hahn series ring. The zero series is assigned order $+\infty$, so the hypothesis includes $x=1$.

The positivity condition is on the difference $x-1$, not on $x$ itself. There is no assumption that the coefficient ring is a field or even a domain.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.isUnit_of_orderTop_pos](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L819 "HahnSeries.isUnit_of_orderTop_pos").
