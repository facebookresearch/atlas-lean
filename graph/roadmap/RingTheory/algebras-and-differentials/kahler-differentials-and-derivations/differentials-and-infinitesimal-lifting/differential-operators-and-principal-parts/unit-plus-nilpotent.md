# Adding a nilpotent element preserves units

Let $R$ be a commutative ring with identity, possibly the zero ring. If $u\in R$ is a unit and $x\in R$ satisfies $x^m=0$ for some integer $m\geq 1$, then $u+x$ is a unit of $R$.

## Depends on

- [Commutative ring with identity](../../../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Nilradical of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/nilradical.md) — the definition of a nilpotent element.
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

None beyond the definitions above.

## Sources

- Keith Conrad, [*Nilpotents, Units, and Zero Divisors for Polynomials*](https://kconrad.math.uconn.edu/blurbs/ringtheory/polynomial-properties.pdf), PDF of 17 May 2021, §2, proof of Theorem 2.2, first paragraph on p. 2, for the general sum rule used before the polynomial case.
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/Nilpotent/Basic.lean`, lines 79–85, `IsNilpotent.isUnit_add_left_of_commute`, for the more general case of commuting elements of a unital ring, including the zero ring.
