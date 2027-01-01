# Multiply transitive groups

Let a group $G$ act on a set $X$. For a natural number $n$, the action is $n$-pretransitive when for any two ordered $n$-tuples of distinct points of $X$, one group element sends every entry of the first tuple to the corresponding entry of the second. Existence of an $n$-tuple is not a separate requirement.

## Idea

The positions of the tuple matter: the same group element must send every coordinate to its prescribed target.

Source: Mathlib, [`MulAction.IsMultiplyPretransitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/MultipleTransitivity.lean#L119 "MulAction.IsMultiplyPretransitive").

## Statements

- [Pretransitivity on ordered tuples of distinct points](transitivity-on-tuples.md)
- [Rank two and double cosets](rank-two-and-double-cosets.md) — detects double transitivity from the double cosets of a point stabilizer.
- [Normalizers acting on fixed tuples](normalizer-on-fixed-tuples.md) — characterizes multiple transitivity on fixed points by conjugacy in a tuple stabilizer.
