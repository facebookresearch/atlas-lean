# The sheaf of smooth maps to a charted space

Let $M,N$ be charted topological spaces whose carriers lie in the same universe. Fix a model with corners for each, in normed vector spaces over one nontrivially normed field $k$. The sheaf of smooth maps to $N$ is a sheaf of sets on $M$: over an open subset $U\subseteq M$ its sections are the $C^\infty$ maps $U\to N$ for the induced charts and fixed models. Restriction to an open subset composes with its inclusion. Compatible sections on an open cover glue to the function with the prescribed local values. Smooth means infinitely differentiable here, not analytic.

## Idea

On the real line, smooth functions on overlapping intervals can be patched when they agree throughout the overlap. No rule for averaging their values is needed. That matters when $N$ is a charted space rather than a vector space: there need not be a way to add two target values at all.

Source: Mathlib, [`smoothSheaf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L93 "smoothSheaf").

## Statements

- [Smooth maps on open subsets as sections](statement.md)
- [Every target value is attained by a smooth germ](every-target-value-is-attained-by-a-smooth-germ.md) — This shows that passing to germs at a point does not rule out any target value.

## Background

- [Smooth map between manifolds](../../smooth-maps-between-manifolds/smooth-map-between-manifolds/README.md)

## In Mathlib

- [`smoothSheaf.eval_germ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/Sheaf/Smooth.lean#L148 "smoothSheaf.eval_germ") — Evaluation of a germ agrees with evaluation of any section representing it.
