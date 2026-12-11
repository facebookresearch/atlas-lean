# Successive rotations add their angles

Let $V$ be a two-dimensional real inner product space with a chosen orientation. For $\theta\in\mathbb R/(2\pi\mathbb Z)$, let $R_\theta$ be rotation about the origin through $\theta$ in this orientation. For all angles $\alpha,\beta$ modulo $2\pi$ and all vectors $v\in V$,

$$
R_\alpha(R_\beta(v))=R_{\alpha+\beta}(v).
$$

Source: Mathlib, [`Orientation.rotation_rotation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Rotation.lean#L144 "Orientation.rotation_rotation").
