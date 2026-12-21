# Partial bijections

A partial equivalence between types $A,B$ records functions in both directions and specified subsets $S$ of $A$ and $T$ of $B$. Each function sends its specified subset into the other. Their composites are the identity on $S$ and $T$, respectively.

## Idea

Only the restrictions must be inverse: values of the total functions outside the designated subsets do not participate in those laws.

## Statements

- [Definition of partial bijections (`PartialEquiv`)](definition-of-partial-bijections.md).

## In Mathlib

- [An alternative representation by optional maps, with matching pairs in the two directions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/PEquiv.lean#L52 "PEquiv").
