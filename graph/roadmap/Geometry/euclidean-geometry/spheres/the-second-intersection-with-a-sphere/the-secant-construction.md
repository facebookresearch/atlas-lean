# The secant construction

Let $S$ be a sphere with centre $c$ in an affine space over a real inner product space. For any point $p$ and direction vector $v$, the second-intersection construction returns the point

$$p - \frac{2\langle v,p-c\rangle}{\langle v,v\rangle}\,v.$$

The quotient is zero when $v=0$. If $p$ lies on $S$ and $v\ne0$, the formula gives the other intersection of the line through $p$ in direction $v$ with $S$, returning $p$ itself when the line is tangent. If $p$ is not on $S$, the formula still applies: it uses the centre, not the radius, so it describes the sphere about $c$ through $p$ instead.

## Sources

Source: Mathlib, [`EuclideanGeometry.Sphere.secondInter`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/SecondInter.lean#L43 "EuclideanGeometry.Sphere.secondInter").
