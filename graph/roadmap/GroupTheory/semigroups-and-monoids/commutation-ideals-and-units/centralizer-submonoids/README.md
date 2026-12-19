# Centralizer submonoids

For a monoid $M$ and a subset $S\subseteq M$, the centralizer of $S$ is the submonoid of $M$ consisting of all $a$ such that $sa=as$ for every $s\in S$. Its multiplication and identity are those of $M$, and $S$ need not itself be a submonoid.

## Idea

The choice of $S$ determines the tests: taking $S=M$ asks for commutation with every possible factor and recovers the centre of $M$.

Sources:

- [Mathlib, `Submonoid.centralizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Centralizer.lean#L37 "Submonoid.centralizer").
- [Mathlib, `Submonoid.centralizer_univ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Submonoid/Centralizer.lean#L76 "Submonoid.centralizer_univ").

## Statements

- [The submonoid commuting with a prescribed set](the-submonoid-commuting-with-a-prescribed-set.md)
- [Centralizing the entire monoid gives its centre](centralizing-the-entire-monoid-gives-its-centre.md) — Choosing the entire carrier as the test set identifies the centralizer with the familiar centre.
