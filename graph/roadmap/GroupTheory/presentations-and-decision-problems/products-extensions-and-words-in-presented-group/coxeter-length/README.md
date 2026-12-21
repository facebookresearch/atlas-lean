# Coxeter length

Let $(W,(s_i)_{i\in I})$ be a Coxeter system: the generators are indexed by a Coxeter matrix, with the corresponding Coxeter presentation. For $w\in W$, its length is the least nonnegative integer $n$ for which some word of $n$ simple generators, multiplied in order, represents $w$. The empty word represents the identity.

## Idea

Appending a generator takes one step, but it need not take you farther from the identity: the same step can undo progress already made. The change in the shortest length is exactly one, up or down.

Source: Mathlib, [CoxeterSystem.length_mul_simple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Coxeter/Length.lean#L178 "CoxeterSystem.length_mul_simple").

## Statements

- [Minimum word length in the simple reflections](minimum-word-length.md) — `CoxeterSystem.length`.
- [Length after multiplying by a simple reflection](one-step-length-change.md) — describes how the length changes in a single generator step.
