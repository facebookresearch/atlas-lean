# Pointwise actions on subsets

Let a monoid $M$ act on a set $X$. The subsets of $M$ form a monoid under setwise multiplication $AB=\{ab:a\in A,\ b\in B\}$ with unit $\{1\}$. It acts on the subsets of $X$ by $A\cdot S=\{a\cdot x:a\in A,\ x\in S\}$. Both the scalar subset $A$ and the subset $S$ being acted on may be empty.

## Idea

A singleton of scalars just takes the image of a subset under one map. A larger scalar set takes the union of all those images; the empty scalar set contributes none.

Source: Mathlib, [`Set.mulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Pointwise/Set/Basic.lean#L175 "Set.mulAction").

## Statements

- [Action of the powerset monoid](powerset-action.md)

## In Mathlib

- [Pointwise scalar multiplication of arbitrary subsets by a set of scalars](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pointwise/Set/Scalar.lean#L79 "Set.smul")
- [Zero acting on a nonempty subset of a pointed set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Action/Pointwise/Set.lean#L81 "Set.zero_smul_set")
