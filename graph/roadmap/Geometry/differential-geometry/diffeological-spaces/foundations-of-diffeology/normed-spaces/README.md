# Diffeology of normed spaces

Let $E$ be a finite-dimensional real normed vector space, possibly of dimension zero. Its standard diffeology takes as plots in each dimension $n\geq 0$ exactly the maps $p:\mathbb R^n\to E$ that are $C^\infty$ in the usual sense of Fréchet differentiation. Its D-topology is the norm topology on $E$.

## Idea

On a normed space the ordinary derivative gives a way to choose plots. The comparison with smooth maps asks whether testing on these plots detects ordinary smoothness.

## Statements

- [The standard diffeology on a finite-dimensional normed space](standard-diffeology.md)
- [Ordinary smoothness implies preservation of plots](smooth-implies-plot-preserving.md) — the forward implication needs no dimension bound.
- [Comparison of smoothness for a finite-dimensional domain](two-notions-of-smoothness.md)

## Background

- [Smooth maps of diffeological spaces](../smooth-maps/README.md)
- [The D-topology](../d-topology/README.md)

## In Mathlib

- [Compatibility with ordinary smoothness](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Diffeology/Basic.lean#L372 "Diffeology.IsContDiffCompatible")
- [A compatible finite-dimensional diffeology equals the normed-space diffeology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Diffeology/Basic.lean#L404 "NormedSpace.isContDiffCompatible_iff_eq_toDiffeology")
