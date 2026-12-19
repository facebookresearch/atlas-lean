# Image of a perpendicular bisector under inversion

Let $P$ be an affine space modelled on a real inner product space, with distance $d(p,q)=\|p-q\|$. Fix $c\in P$ and $R\in\mathbb R\setminus\{0\}$, and let $I$ denote inversion with centre $c$ and radius parameter $R$. For $y\in P$ with $y\ne c$, let $H=\{x\in P:d(x,c)=d(x,y)\}$ be the perpendicular bisector of $c$ and $y$. Its image is the sphere with centre $I(y)$ and radius $R^2/d(y,c)$, with $c$ removed:

$$
I(H)=\left\{z\in P:d(z,I(y))=\frac{R^2}{d(y,c)}\right\}\setminus\{c\}.
$$

Source: Mathlib, [`EuclideanGeometry.image_inversion_perpBisector`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/ImageHyperplane.lean#L68 "EuclideanGeometry.image_inversion_perpBisector").
