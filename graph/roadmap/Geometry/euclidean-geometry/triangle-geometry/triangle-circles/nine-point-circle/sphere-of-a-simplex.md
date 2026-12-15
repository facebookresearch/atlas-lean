# The nine-point sphere of a simplex

Let $A_0,\ldots,A_n$ be affinely independent points in an affine space modelled on a real
inner product space, with its induced distance. Write $G$ for their centroid, $O$ for their
circumcentre (in their affine span), and $R$ for their common distance from $O$.
The nine-point sphere is the sphere in the ambient space with centre $N$ and radius $r$ given by

$$
N=O+\frac{n+1}{n}(G-O),\qquad r=\frac{R}{n}.
$$

The definition includes $n=0$, with division by zero interpreted as zero.

Source: Mathlib, [`Affine.Simplex.ninePointCircle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/NinePointCircle.lean#L52 "Affine.Simplex.ninePointCircle").
