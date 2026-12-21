# Weight spaces of Lie algebra representations

Let a Lie algebra $L$ over a commutative ring $R$ act on a module $M$, and let $\chi:L\to R$ be a function. Its weight space consists of the vectors $v$ such that $[x,v]=\chi(x)v$ for every $x\in L$, and is a Lie submodule of $M$.

## Idea

Fixing one operator only selects one eigenspace. A weight imposes one eigenvalue for each operator at once, so its space is their intersection and may be zero.

## Statements

- [Simultaneous eigenvectors for a weight](simultaneous-eigenvectors-for-a-weight.md) (`LieModule.weightSpace`)

## In Mathlib

- [Bundling a weight as a linear functional when the linear-weights hypothesis holds (`LieModule.Weight.toLinear`)](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Linear.lean#L61 "LieModule.Weight.toLinear").
