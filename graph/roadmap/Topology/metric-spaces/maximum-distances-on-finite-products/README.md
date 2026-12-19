# Maximum distances on finite products

Let $I$ be a finite index type. For each $i\in I$, let $X_i$ be a type equipped with a function $d_i:X_i\times X_i\to[0,\infty]$. The extended distance between tuples $f,g$ in the product is the maximum of the coordinate distances $d_i(f(i),g(i))$, using zero when $I$ is empty.

## Idea

A bound for the product distance tests all coordinates at once. Replacing a sum of coordinate errors by the largest error makes the bound independent of the number of coordinates.

## Statements

- [The extended distance between two tuples (`edist_pi_def`)](the-extended-distance-between-two-tuples.md)

## In Mathlib

- [The real-valued finite-product distance is the same maximum of nonnegative coordinate distances](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Pi.lean#L53 "dist_pi_def")
