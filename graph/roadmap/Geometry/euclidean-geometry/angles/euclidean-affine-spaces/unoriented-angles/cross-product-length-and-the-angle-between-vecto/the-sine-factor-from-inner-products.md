# The sine factor from inner products

Let $u,v$ be vectors in a real inner product space, and let $\theta$ be their unoriented angle, set to $\pi/2$ when either vector is zero. Then

$$
\sin\theta\,\lVert u\rVert\,\lVert v\rVert
=\sqrt{\langle u,u\rangle\langle v,v\rangle-\langle u,v\rangle^2}.
$$

Source: [Mathlib, `InnerProductGeometry.sin_angle_mul_norm_mul_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Basic.lean#L168 "InnerProductGeometry.sin_angle_mul_norm_mul_norm").
