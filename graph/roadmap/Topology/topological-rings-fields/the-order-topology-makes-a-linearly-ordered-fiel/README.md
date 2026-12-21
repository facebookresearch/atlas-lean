# The order topology makes a linearly ordered field a topological ring

Let $K$ be a field with a linear order compatible with its field operations, and give $K$ its order topology. Addition and multiplication are jointly continuous on $K\times K$, and negation is continuous on $K$. In particular the order topology makes $K$ a topological ring. No Archimedean or completeness hypothesis is required.

## Idea

Intervals about zero give a way to measure errors without a real-valued norm. Bounds using the absolute value in the ordered field control the error in a product near any given pair.

## Statements

- [Continuity of the ring operations in the order topology (`IsStrictOrderedRing.topologicalRing`)](continuity-of-the-ring-operations-in-the-order-t.md)

## In Mathlib

- [In an ordered semifield with the order topology and jointly continuous multiplication, inversion is continuous away from zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Order/Field.lean#L100 "IsStrictOrderedRing.toContinuousInv₀")
