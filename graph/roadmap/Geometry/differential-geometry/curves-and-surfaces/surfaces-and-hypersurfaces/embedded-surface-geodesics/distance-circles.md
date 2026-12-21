# Curvature from the lengths of distance circles

Fix an interior point $p$ of a smooth surface embedded in Euclidean three-space with its induced metric. Walk distance $r$ *on the surface* in each direction from $p$. For small positive $r$ the endpoints form a smooth loop. Its circumference is the ordinary Euclidean arclength **along that loop**, not the length of a planar circle drawn with a compass set to $r$. It measures the product $K(p)$ of the two principal curvatures, irrespective of the choice of normal.

## Expansion

- For all sufficiently small $r>0$, $C_r=\{x:d_S(p,x)=r\}$ is an embedded copy of $S^1$: unit-speed shots from $p$ followed for time $r$ trace it once as the initial unit tangent makes one turn. Neither completeness nor planarity of $C_r$ is assumed.
- In an orthonormal tangent frame, let $X(r,\theta)$ be that family of shots with initial velocity $(\cos\theta,\sin\theta)$. The angular speed has the uniform expansion $|X_\theta|=r-K(p)r^3/6+O(r^4)$ for $r\downarrow0$; in particular it starts at zero with right radial derivative one.
- Write $L(r)$ for the length of $C_r$. The induced and ambient arclengths agree on the same traversal, so integration in angle gives $L(r)=2\pi r-(\pi/3)K(p)r^3+o(r^3)$. Equivalently $K(p)=(3/\pi)\lim_{r\downarrow0}(2\pi r-L(r))/r^3$. Isometric patches have the same measurement. A plane and a cylinder unrolled locally illustrate why it does not determine either the pair of principal curvatures or their mean.
- On a sphere of radius $R$, intrinsic radius $r$ gives circumference $2\pi R\sin(r/R)$. The latitude at colatitude $\alpha$ has radius $R\sin\alpha$, and the distance from the pole is $R\alpha$: variation in colatitude alone costs at least $R\alpha$, attained on a meridian. If instead one holds the ambient chord length $h=2R\sin(\alpha/2)$ fixed, the result is $2\pi h\sqrt{1-h^2/(4R^2)}$. Its cubic coefficient is $-\pi/(4R^2)$, not the intrinsic $-\pi/(3R^2)$.

Here is a local calculation of the angular speed without a curvature formula in polar coordinates. Use a tangent-plane graph $z=f(u)$, with $p=0$, $f(0)=0$, $Df(0)=0$. Put $H=D^2f(0)$ in orthonormal coordinates; $K(p)=\det H$ since differentiating the upward normal at the origin gives $-H$ on the tangent plane. Use $v=(\cos\theta,\sin\theta)$, $w=v_\theta$, $a=v^THv$, $b=w^THv$ and $e=w^THw$. The graph equation gives $u''(0)=0$ and $u'''(0)=-aHv$. Thus the horizontal part of $X_\theta$ is $rw-r^3(2bHv+aHw)/6+O(r^4)$, and its vertical part is $r^2 b+O(r^3)$. Squaring, the coefficient at $r^4$ is $b^2-(2b^2+ae)/3=-\det H/3$. Taking the positive square root gives the angular speed above.

Two local facts justify performing this calculation on the distance level. First, the graph system has smooth right-hand side in position and velocity. Take a closed position–velocity box $Q$ within the domain of the system and initial states $y$ in a smaller box a positive distance $\delta$ from its boundary. Choose $T>0$ with $T\sup_Q|F|<\delta$ and $T\sup_Q\|DF\|<1$. On continuous paths $[0,T]\to Q$, the map $Y\mapsto y+\int_0^t F(Y(s))\,ds$ stays in $Q$ by the first bound and is a contraction in the supremum norm by the second. Its solution depends smoothly on $y$: difference quotients converge to the solution of the differentiated integral equation, whose linear integral operator has norm less than one; successive derivatives solve equations with the same operator and known lower-order terms. Shrinking the box and time gives a common interval for the compact circle of directions. Thus Taylor remainders for the angular derivative are uniform. Second, the endpoint map in horizontal coordinates, taking initial velocity $h/T$ to $u(T)$ from rest position $p$, has derivative the identity at $h=0$: the acceleration term is quadratic in velocity. The inverse function theorem makes it one-to-one onto a neighbourhood there. By affine rescaling and the uniform short-arc length comparison, the endpoint for $h=rv$ has distance exactly $r$. Conversely, points of sufficiently small intrinsic distance are in this neighbourhood since chord distance is no greater than surface distance and the surface is embedded. Shrink within the image of a tangent ball on which all the radial segments minimise. This identifies the whole level set, not just a parametrised subset of it.

## Depends on

- [Paths in a graph patch](graph-and-mirror-paths.md)
- [The uniform short-arc comparison](energy-and-short-arcs.md)
- [The level-set normal derivative on tangent arguments](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-second-fundamental-form.md) (in a horizontal chart use the defining function $z-f(u)$)

## Proof depends on

- [Local inversion at a nonsingular differential](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)
- [Taylor remainder in one real variable](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), Exercise E.96, p. 354 (smooth distance circle and circumference, posed as an exercise). Theorem 8.22, pp. 355–356, states the related metric dependence without proof.
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§15B–E, pp. 124–130 (graph paths and small metric balls), §18A, pp. 149–150 (polar parametrisation), §18H, Theorem 18.16 and adjacent display, pp. 161–162. The theorem proves invariance under intrinsic isometries; the circumference expansion is displayed alongside it, not proved there. It is the same result as Paulin's exercise. The tangent-graph Taylor calculation above is a separate derivation.
