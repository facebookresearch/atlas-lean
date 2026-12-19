# Compact valuation balls in a local field

Let $K$ be a field with a nontrivial multiplicative valuation $v$ (not identically one on nonzero elements), carrying its valuation topology, and assume $K$ is locally compact. For every $\gamma$ in the value group with zero, the set $\{x\in K:v(x)\le\gamma\}$ is compact. The radii are taken in the value group of the canonical valuation, with zero adjoined.

## Idea

For the $p$-adic integers, reducing modulo $p^m$ gives a finite cover by balls of radius $p^{-m}$. This is a concrete model for why very small balls need not prevent compactness.

## Statements

- [Closed balls around zero are compact](closed-balls-around-zero-are-compact.md) — `IsNonarchimedeanLocalField.isCompact_closedBall`.

## In Mathlib

- [`instIsNonarchimedeanLocalFieldPadic`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Padics/LocalField.lean#L28 "instIsNonarchimedeanLocalFieldPadic") — the local-field structure of the p-adic rationals.
