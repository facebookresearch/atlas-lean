# Adjoining a fixed point to a scalar action

Let $X$ be a set equipped with a scalar operation by a set $M$. Adjoin a new point $\bot$ and extend each scalar map by applying it on the copy of $X$ and leaving the new point alone. For every $m\in M$, the extended operation satisfies $m\cdot\bot=\bot$.

## Idea

If $X$ is empty, the extended set still has one point. The action there has no old points to move; every scalar fixes the new one.

Source: Mathlib, [`Option.smul_none`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Option.lean#L44 "Option.smul_none").

## Statements

- [Every scalar fixes the extra point](added-point.md)
- [The action on the embedded points](old-points.md) — describes the other case: what happens to a point that was already present.
