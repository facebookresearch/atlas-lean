# Induction from units, prime powers and relatively prime products

Let $A$ be a commutative monoid with zero and unique factorization. Let $P$ be a property of its elements. Suppose:

- $P(0)$ holds, and $P(u)$ holds for every unit $u$;
- $P(p^i)$ holds for each prime element $p$ and every natural number $i$, including zero;
- if $x,y$ are relatively prime and $P(x)$ and $P(y)$ hold, then $P(xy)$ holds.

Then $P(a)$ holds for every $a\in A$. Two elements are relatively prime here when every common divisor is a unit.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [UniqueFactorizationMonoid.induction_on_coprime](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/UniqueFactorizationDomain/Multiplicative.lean#L74 "UniqueFactorizationMonoid.induction_on_coprime").
