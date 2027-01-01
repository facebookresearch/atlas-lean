# How much a geodesic bends on a convex graph

Think of the graph of a smooth function $f$ over a plane. If $D^2f$ is positive semidefinite, the height velocity of a geodesic can increase but cannot decrease. A bound on the slope of the graph then limits the total change of the geodesic's *space* tangent, even on a segment that is not a shortest path. Use arclength $s$ and the upward normal $N$; on a compact unit-speed segment write $\Phi=\int|c''(s)|\,ds$. On a geodesic defined on the whole line, take the supremum of these integrals over compact segments, equivalently the nonnegative improper integral.

## Expansion

- On a unit-speed geodesic segment $c=(u,z)$ in a locally convex graph with $\|\nabla f\|\le m$, combine the graph acceleration equation $u''=-z''\nabla f(u)$ with $z''\ge 0$ to obtain $\|c''\|=z''\sqrt{1+\|\nabla f(u)\|^2}$. Integrate on $[a,b]$ to obtain $\Phi\le\sqrt{1+m^2}\,(z'(b)-z'(a))\le 2m$, using the vertical-speed bound at both endpoints.
- For sharpness on the punctured cone $z=m\|u\|$ with $m>0$, develop its angular cover into the plane and lift a straight line at distance $d>0$ from the developed apex. With unit-speed parameter $s$ measured from the closest point, the developed radial distance is $\sqrt{s^2+d^2}$ and the height is $z(s)=m\sqrt{s^2+d^2}/\sqrt{1+m^2}$. The cone has constant slope, so $\|c''\|=\sqrt{1+m^2}\,z''$ and the bending on $[-S,S]$ is $2mS/\sqrt{S^2+d^2}$. These compact-segment values increase to $2m$ as $S\to\infty$, giving whole-line equality and ruling out any smaller uniform compact-segment bound. The lifted geodesic never passes through the cone point.

## Depends on


- [The acceleration equation on a height graph](graph-and-mirror-paths.md)
- [Length by integration of speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md) (applied to the normal path and the space tangent on compact segments)
- [Testing acceleration in the tangent plane](tangent-acceleration.md)

## Proof depends on

- [The height of a geodesic on a locally convex graph is convex](convex-graph-geodesic-height.md)
- [A locally convex graph has no nonconstant periodic geodesics](no-periodic-convex-graph-geodesics.md)
- [The normal curve bounds the total curvature of a geodesic](geodesic-normal-length-bound.md)
- [A slope bound controls vertical speed on a graph](vertical-speed-under-slope-bound.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §15F, Lemma 15.20 and Exercise 15.21, p. 131; §15G, Exercise 15.23, Theorem 15.24 and Exercise 15.25, pp. 131–132; hints p. 201. For development of a punctured cone compare Exercise 14.1, p. 118 and hint pp. 199–200.
