# Topology from an atlas

Let $H$ be a topological space and $M$ a set. Take a family of partial bijections $e:M\dashrightarrow H$ and a preferred member $e_x$ for each $x\in M$, with $x$ in its domain. For each ordered pair $e,d$ in the family, require the transition $d\circ e^{-1}$ to have open domain in $H$ and to be continuous there. Its domain consists of the points in the image of $e$ whose inverse images lie in the domain of $d$. These data, including both transition requirements, form a charted space core on $M$ modelled on $H$.

## Idea

Only the model space starts with a topology. The charts specify which inverse images of open sets to use on the underlying set.

## Statements

- [Chart data on a set without a topology](chart-data-on-a-set-without-a-topology.md)
- [The charted space induced by chart data](the-charted-space-induced-by-chart-data.md)

## Background

- [Charted space](../charted-space/README.md)

## Sources

- Mathlib, [`ChartedSpaceCore`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/ChartedSpace.lean#L626 "ChartedSpaceCore").
