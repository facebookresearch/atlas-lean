# The second intersection with a sphere

Let $S$ be a sphere with centre $c$ in an affine space over a real inner product space. For any point $p$ and direction vector $v$, the second-intersection construction returns the point

$$p - \frac{2\langle v,p-c\rangle}{\langle v,v\rangle}\,v.$$

The quotient is zero when $v=0$. If $p$ lies on $S$ and $v\ne0$, the formula gives the other intersection of the line through $p$ in direction $v$ with $S$, returning $p$ itself when the line is tangent. If $p$ is not on $S$, the formula still applies: it uses the centre, not the radius, so it describes the sphere about $c$ through $p$ instead.

## Idea

The displacement along the line cancels twice the component of $p-c$ parallel to $v$. A perpendicular direction has no such component, so the point stays put.

## Statements

- [The secant construction](the-secant-construction.md) — `EuclideanGeometry.Sphere.secondInter`.
