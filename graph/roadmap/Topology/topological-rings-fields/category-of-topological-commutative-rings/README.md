# Category of topological commutative rings

An object of the category of topological commutative rings consists of a type, a commutative ring structure with identity on that type, and a topology making addition, multiplication and negation continuous. No separation axiom is imposed.

## Idea

Algebraic homomorphisms are not automatically morphisms here: they must be continuous as well. The topology on a set of ring maps is a further construction, distinct from the topology on either ring.

## Statements

- [Objects of the category of topological commutative rings (`TopCommRingCat`)](objects-of-the-category-of-topological-commutati.md)

## In Mathlib

- [Continuous unital ring homomorphisms as the arrows, with ordinary composition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Category/TopCommRingCat.lean#L59 "TopCommRingCat.instCategory")
- [Pointwise topology on ring maps from a polynomial ring as coefficient maps and variable assignments](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/Ring/Topology.lean#L109 "CommRingCat.HomTopology.mvPolynomialHomeomorph")
