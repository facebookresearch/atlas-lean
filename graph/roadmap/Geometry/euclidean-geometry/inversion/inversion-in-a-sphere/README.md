# Inversion in a sphere

Let $P$ be an affine space modelled on a real inner product space, with distance $d(p,q)=\|p-q\|$. For $c,x\in P$ and $R\in\mathbb R$, inversion multiplies the displacement from $c$ to $x$ by $(R/d(x,c))^2$ and adds the resulting vector to $c$. With division by zero taken as zero, the centre stays fixed; $R=0$ gives the constant map to $c$.

## Idea

For $R\ne 0$, look along a ray from $c$. A point at distance $t>0$ moves along the same ray to distance $R^2/t$. A second inversion brings it back.

## Statements

- [The radial formula for sphere inversion](radial-formula.md)
- [Distance of an inverse point from the centre](distance-to-centre.md)
- [Inverting twice returns the original point](inverting-twice.md)
- [Distance between two inverse points](distance-between-inverse-points.md)

## In Mathlib

- [Ptolemy’s inequality for four points](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L179 "EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist")
