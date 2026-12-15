# Composition of smooth maps

Let $M,N$ and $Q$ be topological spaces with atlases of charts, each with a specified model with corners from its chart space into a normed vector space over a nontrivially normed field $k$. Let $n$ be a nonnegative integer, $\infty$ (smooth regularity) or $\omega$ (analytic regularity). Let $f:M\to N$ be $C^n$ on $S\subseteq M$ and $g:N\to Q$ be $C^n$ on $T\subseteq N$, with regularity understood in the specified charts and models. If $f(S)\subseteq T$, then $g\circ f$ is $C^n$ on $S$. Neither set has to be open.

## Idea

The set on which the second map is regular must contain the image of the first map’s test set.

## Statements

- [Composition on subsets mapped into one another](composition-on-subsets-mapped-into-one-another.md)
- [Regularity of every natural iterate](regularity-of-every-natural-iterate.md)

## Background

- [Smooth map between manifolds](../smooth-map-between-manifolds/README.md)

## In Mathlib

- [Constant maps](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Basic.lean#L188 "contMDiff_const")
- [Inclusion between open subsets](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Basic.lean#L382 "contMDiff_inclusion")

## Sources

- Mathlib, [`ContMDiffOn.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ContMDiff/Basic.lean#L90 "ContMDiffOn.comp").
