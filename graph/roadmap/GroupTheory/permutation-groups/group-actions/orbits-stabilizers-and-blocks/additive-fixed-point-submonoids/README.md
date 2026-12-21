# Additive fixed-point submonoids

Let a monoid $M$ act on an additive monoid $A$, with each scalar preserving addition and zero. The elements $x\in A$ satisfying $m\cdot x=x$ for every $m\in M$ form an additive submonoid of $A$: its operation is the addition of $A$ and its identity is $0_A$.

## Idea

If every scalar leaves $x$ and $y$ unchanged, distributivity makes their sum fixed too. Preservation of zero provides the identity even when there are no other fixed points.

Source: Mathlib, [`FixedPoints.addSubmonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Action/Submonoid.lean#L26 "FixedPoints.addSubmonoid").

## Statements

- [The additive submonoid fixed by an action](fixed-sums.md)
