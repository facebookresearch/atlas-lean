# A commutative semiring with a unique maximal ideal is local

Let $A$ be a commutative semiring with identity. Suppose there is exactly one ideal of $A$ that is maximal among proper ideals. Then $A$ is local: $0 \ne 1$ in $A$, and whenever $a,b \in A$ satisfy $a+b=1$, at least one of $a$ and $b$ is a unit.

Nontriviality is part of the conclusion, not a separate assumption. The hypothesis excludes the zero semiring.

## Sources

- Mathlib, [`IsLocalRing.of_unique_max_ideal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Basic.lean#L71-L82) in `Mathlib.RingTheory.LocalRing.Basic` and the [definition of locality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Defs.lean#L28-L32).
