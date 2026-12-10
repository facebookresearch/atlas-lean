# Boundary of a polygon

Let $R$ be a ring equipped with a partial order, and let $P$ be an affine space modelled on a left $R$-module. For a polygon with vertices $p_0,\ldots,p_{n-1}$ in $P$, its boundary is the union of its $n$ edge segments, including the segment from the last vertex back to the first when $n>0$:

$$
\bigcup_{0\le i<n} E_i.
$$

Here $E_i$ is the [edge segment](edge-segment.md) from $p_i$ to its cyclic successor. This union is empty when $n=0$. The definition describes the trace of the edges, not the boundary of a separately specified filled region.

Source: Mathlib, [`Polygon.boundary`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L71 "Polygon.boundary").
