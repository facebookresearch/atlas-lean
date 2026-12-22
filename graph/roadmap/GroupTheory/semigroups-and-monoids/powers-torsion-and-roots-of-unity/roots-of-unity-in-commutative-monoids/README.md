# Roots of unity in commutative monoids

For a commutative monoid $M$ and a nonnegative integer $n$, the $n$th roots of unity form the subgroup of the unit group of $M$ consisting of all invertible $u$ with $u^n=1$. The subgroup uses multiplication and inversion of units and has identity $1$.

## Idea

The ambient group is the group of units, even when the original object is only a monoid.

Source: [Mathlib, `rootsOfUnity`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RootsOfUnity/Basic.lean#L59 "rootsOfUnity").

## Statements

- [The subgroup cut out by a power equation](the-subgroup-cut-out-by-a-power-equation.md)
- [Roots of unity of exponent zero](roots-of-unity-of-exponent-zero.md) — This specializes the subgroup definition to $n=0$: the power equation imposes no restriction, so every unit belongs.
