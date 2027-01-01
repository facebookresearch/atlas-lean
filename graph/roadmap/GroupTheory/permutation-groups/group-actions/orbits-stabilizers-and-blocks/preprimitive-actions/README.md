# Preprimitive actions

Let $M$ be a set of scalars with an operation $M\times X\to X$. The operation is preprimitive if both conditions hold: every $x\in X$ can be sent to any $y\in X$ by a scalar, and every subset whose distinct scalar translates are disjoint is either all of $X$ or has at most one element. No nonemptiness of $X$ or group law on $M$ is assumed.

## Idea

For the action of all permutations on three letters, a two-element subset can be sent to another two-element subset meeting it in just one letter. Such a subset is not a block; the singletons and the whole set pose no obstruction.

Source: Mathlib, [`MulAction.IsPreprimitive`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Primitive.lean#L91 "MulAction.IsPreprimitive").

## Statements

- [Pretransitivity with only trivial blocks](definition.md)
- [Primitivity and connected orbital graphs](primitivity-and-connected-orbital-graphs.md)
