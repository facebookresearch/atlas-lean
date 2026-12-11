# The radial formula for sphere inversion

Let $P$ be an affine space modelled on a real inner product space, with distance $d(p,q)=\|p-q\|$. For a centre $c\in P$ and a parameter $R\in\mathbb R$, the inversion $I_{c,R}:P\to P$ is defined by

$$
I_{c,R}(x)=c+\left(\frac{R}{d(x,c)}\right)^2(x-c).
$$

Here $x-c$ is the displacement from $c$ to $x$. Division by zero is taken to give zero, so the formula assigns $c$ to $c$. The parameter need not be positive; for $R=0$ the formula assigns $c$ to every point.

Source: Mathlib, [`EuclideanGeometry.inversion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/Basic.lean#L45 "EuclideanGeometry.inversion").
