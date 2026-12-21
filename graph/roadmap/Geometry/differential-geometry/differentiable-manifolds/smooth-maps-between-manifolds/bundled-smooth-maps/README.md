# Bundled smooth maps

Let $M$ and $N$ be topological spaces with atlases of charts, each with a specified model with corners from its chart space into a normed vector space over a nontrivially normed field $k$. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). A bundled map of class $C^n$ from $M$ to $N$ consists of a function $f:M\to N$ and a proof that it is $C^n$ for those models. This means that at each point the map is continuous and its expression in the preferred extended charts has the stated regularity within the source model range.

## Idea

The regularity witness is part of the map’s data, but equality is tested on the values of the underlying function.

## Statements

- [A function bundled with its regularity witness](a-function-bundled-with-its-regularity-witness.md)
- [Pointwise equality of bundled maps](pointwise-equality-of-bundled-maps.md)
- [Composition in the space of bundled maps](composition-in-the-space-of-bundled-maps.md)

## Background

- [Smooth map between manifolds](../smooth-map-between-manifolds/README.md)

## Sources

- Mathlib, [`ContMDiffMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiffMap.lean#L41 "ContMDiffMap").
- Mathlib, [`ContMDiff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Defs.lean#L211 "ContMDiff").
