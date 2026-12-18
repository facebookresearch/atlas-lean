# Multiply transitive groups

Let a group $G$ act on a set $X$. For a natural number $n$, the action is $n$-pretransitive when for any two ordered $n$-tuples of distinct points of $X$, one group element sends every entry of the first tuple to the corresponding entry of the second. Existence of an $n$-tuple is not a separate requirement.

## Idea

The positions of the tuple matter: the same group element must send every coordinate to its prescribed target.

Source: Mathlib, [`MulAction.IsMultiplyPretransitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L119 "MulAction.IsMultiplyPretransitive").

## Statements

- [Pretransitivity on ordered tuples of distinct points](transitivity-on-tuples.md)

## Background

- [Double pretransitivity implies preprimitivity](../wreath-products-primitive-actions/double-transitivity-implies-primitivity.md)
