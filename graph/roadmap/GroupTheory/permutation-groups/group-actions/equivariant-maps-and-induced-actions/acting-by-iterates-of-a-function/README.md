# Acting by iterates of a function

Fix a function $f:X\to X$. The monoid of iteration numbers for $f$ consists of wrappers around natural numbers, with product given by adding the numbers and identity given by zero. For every natural number $n$ and $x\in X$, the scalar represented by $n$ sends $x$ to the $n$-fold iterate of $f$ at $x$, with the zeroth iterate the identity.

## Idea

The identity step does nothing: its iteration number is zero. Composing a run of $m$ steps with a run of $n$ steps uses $m+n$ steps, so addition is the multiplication law on the acting copy of the natural numbers.

Source: Mathlib, [`IterateMulAct.mk_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/IterateAct.lean#L64 "IterateMulAct.mk_smul").

## Statements

- [Applying an iteration scalar](iterate-as-action.md)
