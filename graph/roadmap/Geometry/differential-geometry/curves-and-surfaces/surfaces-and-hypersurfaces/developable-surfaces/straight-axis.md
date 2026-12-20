# Bending the plane with one axis kept straight

Let $F$ be a smooth bijection of the entire Euclidean plane onto a smooth embedded surface in three-space, preserving lengths of curves. Assume one complete coordinate axis maps isometrically onto a straight line. Choose the origin, the sense of height and rigid coordinates so that $F(0,v)=(0,0,v)$. The length of a path in the sheet is preserved; the chord joining its ends in space can be shorter.

## Expansion

- For any $p,q\in\mathbb R^2$, the space chord satisfies $|F(p)-F(q)|\le |p-q|$: the image of the planar segment furnishes a path of that length between its ends.
- Write $F(u,v)=(w,z)$ with $w\in\mathbb R^2$. Comparing with both anchors $(0,\pm A)$ gives $|w|^2+(z\mp A)^2\le u^2+(v\mp A)^2$. After cancellation of $A^2$, the two inequalities as $A\to\infty$ force $z=v$.
- For fixed $u$, compare the images of $(u,v_1)$ and $(u,v_2)$. Their height difference already exhausts the chord bound, so their horizontal components agree. Hence $F(u,v)=(c(u),v)$; since $v$ ranges over all reals each such image is a whole line. Merely prescribing a finite straight segment does not give the two distant anchors.
- The transverse section $c$ is a smooth embedded unit-speed plane curve. Conversely any such $c$ on all of $\mathbb R$ gives an intrinsic isometry $(u,v)\mapsto(c(u),v)$ onto its image: its coordinate velocities are orthonormal, even when $c$ bends.
- In particular, take $c$ to be a parabola parametrised by arclength on all of $\mathbb R$. Its cylinder is intrinsically a plane but not congruent to one: in the ruling direction its principal curvature is zero, whereas along the transverse section the bend at the vertex is nonzero. This is a bijective bending, not a periodic wrapping of the plane.

## Depends on

- [Length as the integral of speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)

## Proof depends on

- [Straight segments and a test for flatness](ruled-patches.md)
- [Metric in local coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=161), v7, §18G, pp. 160–161, Exercise 18.15 and its semisolution p. 204 (two distant points on a whole straight axis); §14A, p. 118 (the plane and a parabolic cylinder).
