# Smooth maps of diffeological spaces

Let $X$ and $Y$ be diffeological spaces. A map $f:X\to Y$ is **smooth** if for every integer $n\geq 0$ and every plot $p:\mathbb R^n\to X$, the composite $f\circ p:\mathbb R^n\to Y$ is a plot of $Y$.

## Idea

Instead of differentiating a map between two abstract sets, follow a plot into the first set and ask whether the resulting family is a plot in the second.

## Statements

- [Smoothness tested by plots](smoothness.md)
- [Composition of smooth maps](composition.md)
- [Plots are exactly the smooth maps from Euclidean space](plots-as-smooth-maps.md) — the criterion when the domain is Euclidean.

## Background

- [Plots and diffeologies](../plots/README.md)

## In Mathlib

- [The identity is smooth](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Diffeology/Basic.lean#L250 "Diffeology.dSmooth_id")
- [Constant maps are smooth](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Diffeology/Basic.lean#L264 "Diffeology.dSmooth_const")
