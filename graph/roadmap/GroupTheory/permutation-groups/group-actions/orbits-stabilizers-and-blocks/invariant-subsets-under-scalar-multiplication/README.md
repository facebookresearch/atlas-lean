# Invariant subsets under scalar multiplication

Given sets $M$ and $X$ with a scalar operation $M\times X\to X$, a subaction consists of a carrier $S\subseteq X$ and the condition $m\cdot x\in S$ for every $m\in M$ and $x\in S$. The operation on $S$ is inherited from $X$. There is no requirement that $S$ be nonempty or that $M$ be a monoid.

## Idea

The empty subset always passes the closure test, since there is no starting point in it. For a nonempty subset one must check that each allowed move stays inside; the definition does not require the restricted maps to be surjective.

Source: Mathlib, [`SubMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/SubMulAction.lean#L199 "SubMulAction").

## Statements

- [A subset closed under the scalar operation](subaction-carrier.md)
