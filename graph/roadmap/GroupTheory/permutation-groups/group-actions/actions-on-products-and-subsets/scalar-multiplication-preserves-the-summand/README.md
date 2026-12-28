# Scalar multiplication preserves the summand

Let $I$ be a set indexing a family of sets $X_i$ in a common universe, and let a set $M$ of scalars be equipped with an operation $M\times X_i\to X_i$ on each summand. On the disjoint union the scalar operation satisfies $m\cdot(i,x)=(i,m\cdot x)$ for every $i\in I$, $x\in X_i$ and $m\in M$. No multiplication on $M$ is needed.

## Idea

An element of a disjoint union carries a tag identifying its summand. Even when two summands have identical underlying sets, acting on a point never changes its tag.

Source: Mathlib, [`Sigma.smul_mk`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Sigma.lean#L46 "Sigma.smul_mk").

## Statements

- [The index of a tagged point stays fixed](tagged-points.md)
- [Scalar multiplication on a binary disjoint union](binary-sum.md) — specializes the tagged-point formula to two summands.
