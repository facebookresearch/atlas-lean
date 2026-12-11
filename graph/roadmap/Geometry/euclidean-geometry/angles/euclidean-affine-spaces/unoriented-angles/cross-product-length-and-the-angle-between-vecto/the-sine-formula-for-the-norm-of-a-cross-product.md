# The sine formula for the norm of a cross product

Let $a,b\in\mathbb{R}^3$ with its standard Euclidean inner product. Write $a\times b$ for their usual coordinate cross product and $\theta$ for their unoriented angle. Using the Euclidean norm for all three vectors, one has

$$
\lVert a\times b\rVert=\lVert a\rVert\,\lVert b\rVert\sin\theta.
$$

The angle is $\pi/2$ if either vector is zero.

Source: [Mathlib, `InnerProductGeometry.norm_ofLp_crossProduct`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/CrossProduct.lean#L29 "InnerProductGeometry.norm_ofLp_crossProduct").
