# An iteration scalar applies the corresponding iterate

Let $X$ be a set, let $f:X\to X$, and write $[n]$ for the iteration scalar labelled by $n\in\mathbb N$. For each $x\in X$, $[n]\cdot x$ is the result of applying $f$ to $x$ exactly $n$ times. In particular, $[0]\cdot x=x$.

## Idea

Take $f(x)=x+1$ on the natural numbers. The scalar represented by $3$ sends $5$ to $8$: the successive values are $6,7,8$. In general, the scalar represented by $n$ sends $x$ to $x+n$.

Source: Mathlib, [`IterateMulAct.mk_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/IterateAct.lean#L64 "IterateMulAct.mk_smul").

## Statements

- [Applying an iteration scalar](iterate-as-action.md)
