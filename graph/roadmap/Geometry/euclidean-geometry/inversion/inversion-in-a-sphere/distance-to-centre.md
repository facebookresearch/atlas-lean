# Distance of an inverse point from the centre

Let $P$ be an affine space modelled on a real inner product space, with distance $d(p,q)=\|p-q\|$. Fix a centre $c\in P$ and a real radius parameter $R$, and write $I$ for the [inversion](radial-formula.md) with centre $c$ and real radius parameter $R$. For every $x\in P$,

$$
d(I(x),c)=\frac{R^2}{d(x,c)}.
$$

This includes $R=0$ and $x=c$: when the denominator is zero the quotient is defined to be zero.

Source: Mathlib, [`EuclideanGeometry.dist_inversion_center`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L95 "EuclideanGeometry.dist_inversion_center").
