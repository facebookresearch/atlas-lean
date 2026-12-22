# Centralizer submonoids

Let $M$ be a monoid and $S\subseteq M$ any subset. Its centralizer is the submonoid of all $a\in M$ satisfying $sa=as$ for every $s\in S$. It inherits multiplication and identity from $M$; $S$ need not be a submonoid.

## Idea

The choice of $S$ determines the tests: taking $S=M$ asks for commutation with every possible factor and recovers the centre of $M$.

Sources:

- [Mathlib, `Submonoid.centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Centralizer.lean#L37 "Submonoid.centralizer").
- [Mathlib, `Submonoid.centralizer_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Centralizer.lean#L76 "Submonoid.centralizer_univ").

## Statements

- [The submonoid commuting with a prescribed set](the-submonoid-commuting-with-a-prescribed-set.md)
- [Centralizing the entire monoid gives its centre](centralizing-the-entire-monoid-gives-its-centre.md) — Choosing the entire carrier as the test set identifies the centralizer with the familiar centre.

## In Mathlib

- [Centralizing a subset of a semigroup, without an identity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Subsemigroup/Centralizer.lean#L38 "Subsemigroup.centralizer")
