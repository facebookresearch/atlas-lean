# Nondegenerate edges of a polygon

Let $p_0,\ldots,p_{n-1}$ be an $n$-vertex polygon in a set $P$, where $n$ is any nonnegative integer. The polygon has nondegenerate edges if, for every vertex index $i$, the point $p_i$ differs from the point at the next index in cyclic order. This comparison includes the last vertex and the first.

For the empty family the condition is vacuous; for a one-vertex family it fails because the unique vertex is its own successor.

Source: Mathlib, [`Polygon.HasNondegenerateEdges`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L42 "Polygon.HasNondegenerateEdges").
