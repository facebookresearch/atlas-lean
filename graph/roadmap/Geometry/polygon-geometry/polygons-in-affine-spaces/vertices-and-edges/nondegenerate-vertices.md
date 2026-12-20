# Nondegenerate vertices of a polygon

Let $P$ be an affine space modelled on a left module over a ring $R$. Let $p_0,\ldots,p_{n-1}$ be a polygon in $P$ with $n>0$. The polygon has nondegenerate vertices over $R$ if for every index $i$, the ordered triple

$$
(p_i,p_{i+1},p_{i+2})
$$

is affinely independent over $R$. The indices are taken modulo $n$, including for $n=1$ and $n=2$. This tests consecutive triples, not every choice of three vertices.

Source: Mathlib, [`Polygon.HasNondegenerateVertices`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L77 "Polygon.HasNondegenerateVertices").
