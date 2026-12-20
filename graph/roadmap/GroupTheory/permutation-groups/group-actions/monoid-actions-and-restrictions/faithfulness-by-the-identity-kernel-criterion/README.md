# Faithfulness by the identity-kernel criterion

Let a group $G$ act on a set $X$, possibly empty. The action is faithful, meaning that elements acting identically on every point must be equal, if and only if every $g\in G$ satisfying $g\cdot x=x$ for all $x\in X$ is the identity.

## Idea

Instead of comparing the actions of two elements $a$ and $b$ point by point, compare the action of $a^{-1}b$ with the identity action. The criterion tests just this one kind of comparison.

Source: Mathlib, [`faithfulSMul_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Faithful.lean#L91 "faithfulSMul_iff").

## Statements

- [Recognising faithfulness by elements fixing every point](identity-kernel.md)
