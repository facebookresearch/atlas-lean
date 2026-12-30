# A right inverse gives a unit in a directly finite monoid

Let $M$ be a directly finite monoid: for all $x,y\in M$, the equality $xy=1$ implies $yx=1$. If $a,b\in M$ satisfy $ab=1$, then $a$ is a unit, meaning that it has a two-sided inverse in $M$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsUnit.of_mul_eq_one](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Units/Defs.lean#L392 "IsUnit.of_mul_eq_one"), with direct finiteness as in [IsDedekindFiniteMonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Monoid.lean#L47 "IsDedekindFiniteMonoid").
