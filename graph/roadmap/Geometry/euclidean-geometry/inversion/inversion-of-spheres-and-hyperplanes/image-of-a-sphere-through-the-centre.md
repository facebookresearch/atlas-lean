# Image of a sphere through the inversion centre

Let $P$ be an affine space modelled on a real inner product space, with distance $d(p,q)=\|p-q\|$. Fix $c\in P$ and $R\in\mathbb R\setminus\{0\}$, and let $I$ denote [inversion](../inversion-in-a-sphere/radial-formula.md) with centre $c$ and radius parameter $R$, taking $I(c)=c$. Take $y\in P$ different from $c$. The image of the sphere with centre $y$ and radius $d(y,c)$ is

$$
I\bigl(\{x\in P:d(x,y)=d(y,c)\}\bigr)
=\{c\}\cup\{z\in P:d(z,c)=d(z,I(y))\}.
$$

The second set on the right is the perpendicular bisector of $c$ and $I(y)$.

Source: Mathlib, [`EuclideanGeometry.image_inversion_sphere_dist_center`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Inversion/ImageHyperplane.lean#L80 "EuclideanGeometry.image_inversion_sphere_dist_center").
