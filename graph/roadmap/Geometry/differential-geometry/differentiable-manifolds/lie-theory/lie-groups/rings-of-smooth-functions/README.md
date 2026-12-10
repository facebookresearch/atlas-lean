# Rings of smooth functions

Let $N$ and $R$ be charted topological spaces with models with corners in
normed spaces over a nontrivially normed field $k$. Fix a regularity order
$n$: a nonnegative integer, $\infty$ (smooth), or $\omega$ (analytic).
If $R$ is a ring whose charts make it a $C^n$ manifold with $C^n$ addition
and multiplication, the $C^n$ maps $N\to R$ form a ring under pointwise
operations.

## Idea

To multiply two functions, multiply their values in $R$ at each point.
Restriction keeps that calculation unchanged on a smaller open set;
evaluation at a point reads off just one value.

## Statements

- [The pointwise ring of smooth functions](pointwise-ring.md)
- [Evaluation at a point](evaluation.md)
- [Restriction to an open subset](restriction.md)

## Background

- [Smooth monoids and smooth rings](../smooth-monoids-and-smooth-rings/README.md)

## In Mathlib

- [The algebra structure for functions valued in a normed $k$-algebra with $C^n$ ring operations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Algebra/SmoothFunctions.lean#L285 "ContMDiffMap.algebra").
