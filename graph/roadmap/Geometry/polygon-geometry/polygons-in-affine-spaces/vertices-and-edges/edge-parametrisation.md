# Affine parametrisation of a polygon edge

Let $R$ be a ring and $P$ an affine space modelled on a left $R$-module $V$. Choose a vertex $p_i$ of an $n$-vertex polygon in $P$, and let $p_j$ be its cyclic successor (so $j=0$ when $i=n-1$). The $i$-th edge parametrisation is the affine map $e_i:R\to P$ given by

$$
e_i(t)=p_i+t(p_j-p_i).
$$

Here $p_j-p_i$ is the displacement in $V$ and adding a vector to a point means translating the point. The parameter ranges over the whole ring, not just the interval from zero to one. For coincident endpoints the map is constant.

Source: Mathlib, [`Polygon.edgePath`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Polygon/Basic.lean#L56 "Polygon.edgePath").
