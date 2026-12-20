# Finite-dimensional topological vector spaces

Let $k$ be a complete nontrivially normed field and let $E,F$ be topological vector spaces over $k$: their additive groups are topological groups and scalar multiplication is jointly continuous. If $E$ is finite dimensional and Hausdorff, every $k$-linear map $E\to F$ is continuous. There is no dimension or separation requirement on $F$.

## Idea

A finite basis reduces the map to a finite sum of scalar multiples of fixed image vectors. What makes this a topological argument is that the coordinates on the domain are themselves continuous under the stated hypotheses.

## Statements

- [Automatic continuity from a finite-dimensional Hausdorff space (`LinearMap.continuous_of_finiteDimensional`)](automatic-continuity-from-a-finite-dimensional-h.md)

## In Mathlib

- [Bundling bilinear maps on finite-dimensional Hausdorff factors as iterated continuous linear maps over a complete nontrivially normed field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/FiniteDimensionBilinear.lean#L36 "LinearMap.toContinuousBilinearMap")
