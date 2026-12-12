# Distance between two inverse points

Let $P$ be an affine space modelled on a real inner product space, with distance $d(p,q)=\|p-q\|$. Fix a centre $c\in P$ and a real radius parameter $R$, and write $I$ for inversion with centre $c$ and parameter $R$. If $x,y\in P$ are both different from $c$, then

$$
d(I(x),I(y))=\frac{R^2}{d(x,c)\,d(y,c)}\,d(x,y).
$$

The points $x$ and $y$ may coincide, and $R$ may be zero.

Source: Mathlib, [`EuclideanGeometry.dist_inversion_inversion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L156 "EuclideanGeometry.dist_inversion_inversion").
