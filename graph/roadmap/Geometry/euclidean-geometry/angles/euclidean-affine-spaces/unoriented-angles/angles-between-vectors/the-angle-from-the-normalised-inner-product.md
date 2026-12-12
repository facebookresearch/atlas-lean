# The angle from the normalised inner product

For vectors $u,v$ in a real inner product space, the unoriented angle $\theta(u,v)$ is the real number

$$
\theta(u,v)=\arccos\!\left(\frac{\langle u,v\rangle}{\lVert u\rVert\,\lVert v\rVert}\right).
$$

Here $\arccos$ takes values in $[0,\pi]$. The quotient is defined as zero when its denominator vanishes, so a zero vector makes the angle $\pi/2$.

Source: [Mathlib, `InnerProductGeometry.angle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Unoriented/Basic.lean#L41 "InnerProductGeometry.angle").
