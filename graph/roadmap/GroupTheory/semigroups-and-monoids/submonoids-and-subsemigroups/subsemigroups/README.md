# Subsemigroups

Let $M$ be a set with a binary multiplication. A subsemigroup of $M$ is a subset $S$ closed under that multiplication: if $x,y\in S$, then $xy\in S$. Its product is the one inherited from $M$. Neither an identity nor associativity is required by this definition.

## Idea

With no identity required, an empty generating set produces an empty subsemigroup: binary multiplication cannot supply a first element.

Sources:

- [Mathlib, `Subsemigroup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subsemigroup/Defs.lean#L80 "Subsemigroup").
- [Mathlib, `Subsemigroup.closure_empty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subsemigroup/Basic.lean#L215 "Subsemigroup.closure_empty").
- [Mathlib, `Subsemigroup.notMem_bot`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Subsemigroup/Defs.lean#L183 "Subsemigroup.notMem_bot").

## Statements

- [Multiplication-closed subsets](multiplication-closed-subsets.md)
- [The least subsemigroup containing a set](the-least-subsemigroup-containing-a-set.md) — This constructs a subsemigroup from generators rather than requiring a multiplication-closed carrier as input.
