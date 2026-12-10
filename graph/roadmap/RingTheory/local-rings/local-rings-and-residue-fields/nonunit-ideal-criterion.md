# The nonunit ideal criterion for a local ring

For a commutative ring $A$ with identity, write $N$ for the set of elements without a multiplicative inverse. Then $A$ has exactly one maximal ideal if and only if $N$ is an ideal of $A$. When this holds, $N$ itself is that maximal ideal; its complement is the group of units.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../Algebra/rings-and-fields/commutative-ring-with-identity.md)
- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)
- [Local ring](local-ring.md)

## Proof depends on

- [Ideal of a ring](../../commutative-rings/ideal.md)
- [Unit: an element with a two-sided inverse](../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Expansion

A proof needs [An element of a commutative ring is a unit if and only if it lies in no maximal ideal](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/unit-iff-in-no-maximal-ideal.md) (Altman–Kleiman, Corollary (2.31), p. 10).

## Remarks

The [formal sufficient condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Basic.lean#L34 "IsLocalRing.of_nonunits_add") uses closure under addition in a nontrivial semiring. In the opposite direction, [membership in the maximal ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/MaximalIdeal/Basic.lean#L29 "IsLocalRing.mem_maximalIdeal") identifies nonunits once the commutative semiring is local.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013, Chapter 3, Lemma (3.6) and proof, p. 11; §(1.1), p. 1, for the ring and unit conventions.
