# Edge segment of a polygon

Let $R$ be a ring equipped with a partial order, and let $P$ be an affine space modelled on a left $R$-module. For a vertex $p_i$ of an $n$-vertex polygon in $P$, let $p_j$ denote the next vertex in cyclic order. The $i$-th edge, as a set of points, is the affine segment from $p_i$ to $p_j$:

$$
E_i=\{p_i+t(p_j-p_i)\mid t\in R,\ 0\le t\le 1\}.
$$

The difference of points is a vector; the sum in the formula translates $p_i$ by the scaled vector. The endpoints are not required to be distinct.

Source: Mathlib, [`Polygon.edgeSet`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L61 "Polygon.edgeSet").
