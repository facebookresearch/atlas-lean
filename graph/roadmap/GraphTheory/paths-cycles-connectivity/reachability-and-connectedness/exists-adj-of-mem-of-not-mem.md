# An edge leaves every nonempty proper vertex set of a preconnected graph

Let `G` be a
preconnected simple graph, so that any two vertices are joined by a walk, and let `s` be a set of
vertices of `G` with `u ∈ s` and `v ∉ s`. Then some edge of `G` joins a vertex `x ∈ s` to a
vertex `y ∉ s`.

## Sources

- derived here, from a walk from `u` to `v` and Mathlib's `SimpleGraph.Walk.exists_boundary_dart`.
