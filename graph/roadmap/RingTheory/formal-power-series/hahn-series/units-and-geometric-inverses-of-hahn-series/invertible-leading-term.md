# An invertible leading coefficient and exponent suffice for a unit

Let $R$ be a commutative ring with identity and $G$ a linearly ordered additive commutative monoid in which translation preserves and reflects order. For a nonzero Hahn series $x$ over $R$ on $G$, let $a$ be its least support exponent and $c$ its coefficient at $a$. For $x=0$ use the conventions $a=0$ and $c=0$.

If $c$ is a unit of $R$ and $a$ has an additive inverse in $G$ (there is $b\in G$ with $a+b=0$), then $x$ is a unit. This is a sufficient condition; it assumes neither that every exponent is invertible nor that $R$ has no zero divisors.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L810 "HahnSeries.isUnit_of_isUnit_leadingCoeff_AddUnitOrder").
