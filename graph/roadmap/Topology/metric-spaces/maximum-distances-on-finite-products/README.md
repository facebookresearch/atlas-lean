# Maximum distances on finite products

Let $(X_i)_{i\in I}$ be a family with extended distance functions indexed by a finite type. The extended distance between tuples $f,g$ in the product is the maximum of the coordinate distances $d_i(f(i),g(i))$, using zero when $I$ is empty.

## Idea

A bound for the product distance tests all coordinates at once. Replacing a sum of coordinate errors by the largest error makes the bound independent of the number of coordinates.

## Statements

- [The extended distance between two tuples (`edist_pi_def`)](the-extended-distance-between-two-tuples.md)

## In Mathlib

- [The real-valued finite-product distance is the same maximum of nonnegative coordinate distances](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Pi.lean#L53 "dist_pi_def")
