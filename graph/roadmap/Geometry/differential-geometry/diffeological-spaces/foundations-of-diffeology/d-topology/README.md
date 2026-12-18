# The D-topology

Let $X$ be a diffeological space and $U$ a subset of $X$. Then $U$ is open in the D-topology of $X$ if and only if $p^{-1}(U)$ is open in $\mathbb R^n$ for every integer $n\geq 0$ and every plot $p:\mathbb R^n\to X$.

## Idea

The space may have no coordinates of its own. A plot lets us test a proposed open set in its parameter space, where openness already has a meaning.

## Statements

- [Open sets in the D-topology](open-sets.md)
- [Continuity of plots](continuity-of-plots.md)
- [Continuity of smooth maps in the D-topologies](continuity-of-smooth-maps.md)

## Background

- [Plots and diffeologies](../plots/README.md)
- [Smooth maps of diffeological spaces](../smooth-maps/README.md)

## In Mathlib

- [Compatibility of a given topology with the D-topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Diffeology/Basic.lean#L355 "Diffeology.IsDTopologyCompatible")
