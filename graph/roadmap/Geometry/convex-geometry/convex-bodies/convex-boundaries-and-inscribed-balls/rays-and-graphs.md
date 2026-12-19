# Parametrising a convex boundary from inside or from infinity

A point inside a compact solid provides directions indexed by the sphere. For an unbounded strictly convex solid, a direction in which it extends indefinitely plays a different role: projection along that direction gives coordinates on an open plane domain. Neither description says that the induced metric agrees with the metric of its parameter domain.

## Expansion

- Let $C\subset\mathbb R^3$ be a compact convex body with smooth boundary, and let $o$ lie in its interior. For $u\in S^2$, the intersection of the ray $o+t u$, $t\geq0$, with $C$ is a closed interval of positive finite length. Its far endpoint is the only point of the ray on $\partial C$: the open segment from an interior point to a point of $C$ is interior.
- For smooth boundary the ray is transverse at that endpoint: a supporting tangent plane cannot contain both the endpoint and the interior point $o$. Thus the radial distance $\rho(u)$ is positive and smooth, and $u\mapsto o+\rho(u)u$ is a diffeomorphism onto the boundary, with inverse given by the direction from $o$. No positive lower curvature bound is required.
- Now take a closed unbounded strictly convex solid with smooth boundary in $\mathbb R^3$. It has a recession ray: from an interior point, join points tending to infinity and pass to a limit of the unit directions. If $e$ is the direction of a ray in the solid, every point of the solid can move any nonnegative distance along $e$ without leaving it, by taking limits of chords to distant points on the ray.
- Suppose also that the boundary is connected. Choose a recession direction $e$ as the upward direction. A line parallel to $e$ meeting the boundary meets it only once and is not tangent: a tangent line of this kind would leave a ray in a supporting plane. The boundary is a smooth convex graph over an open convex region $U\subseteq e^\perp$; at a finite edge of $U$ the height tends to $+\infty$. The domain can be proper. For example, $f(v)=-\log(1-|v|^2)$ on the open unit disc has positive-definite Hessian $2I/(1-|v|^2)+4vv^{\mathsf T}/(1-|v|^2)^2$ and diverges at the circle. Its epigraph is a closed strictly convex solid projecting onto just that disc.
- A connected noncompact properly embedded smooth surface without boundary and with $K>0$ is homeomorphic to $\mathbb R^2$. This is a classification as a topological surface. Neither a global diffeomorphism with the plane nor an isometry is asserted here.
- Such a positive-curvature surface is contained, after a rigid motion, in a one-sided solid circular cone $z\geq m\sqrt{x^2+y^2}$ for some $m>0$. The apex and axis may be chosen for the surface. A cone containment is not a claim that the surface is itself ruled.

## Depends on

- [Local and global convex sides](convex-side.md)
- [The supporting affine approximation to a differentiable convex function](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Inverse function theorem for the coordinate map](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- [Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §12D, Theorems 12.14 and 12.16 and Exercises 12.15, 12.17–12.19, pp.108–109; semisolutions pp.197–198. The radial result is smooth, whereas the plane conclusion used from Exercise 12.18 is topological. The logarithmic graph above is an example, not an assertion attributed to the notes.
