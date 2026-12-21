# How much a geodesic bends on a convex graph

Think of the graph of a smooth function $f$ over a plane. If $D^2f$ is positive semidefinite, the height velocity of a geodesic can increase but cannot decrease. A bound on the slope of the graph then limits the total change of the geodesic's *space* tangent, even on a segment that is not a shortest path. Use arclength $s$ and the upward normal $N$; on a compact unit-speed segment write $\Phi=\int|c''(s)|\,ds$. On a geodesic defined on the whole line, take the supremum of these integrals over compact segments, equivalently the nonnegative improper integral.

## Expansion

- For $c=(u,z)$ on a locally convex graph, $z''=D^2f(u)[u',u']/(1+|\nabla f|^2)\ge0$. There is no nonconstant smooth periodic geodesic on such a graph: a periodic convex height is constant, forcing $u''=-z''\nabla f=0$ and then $u$ constant by periodicity.
- On *any* smooth surface carrying a unit normal $N$ along a unit-speed geodesic segment, $\Phi\le L(N\circ c)$. In fact $c''$ is normal and $\langle c'',N\rangle=-\langle c',(N\circ c)'\rangle$, giving the pointwise speed comparison. Convexity is not needed for this bound.
- If $|\nabla f|\le m$ on the convex graph patch, then $|z'|\le m/\sqrt{1+m^2}$ by unit speed, and $|c''|=z''\sqrt{1+|\nabla f|^2}$. Integrating over a segment gives $\Phi\le\sqrt{1+m^2}\,(z'(b)-z'(a))\le2m$.
- The constant $2m$ is attained over a whole two-sided geodesic on the punctured cone $z=m|u|$, $m>0$. Develop its angular cover into the plane and lift a straight line missing the developed apex. Its developed distance from the apex is $\sqrt{s^2+d^2}$ in a suitable unit-speed clock, with $d>0$. Thus $z=m\sqrt{s^2+d^2}/\sqrt{1+m^2}$, so on $[-S,S]$ the bending is $2mS/\sqrt{S^2+d^2}$: here $|c''|=\sqrt{1+m^2}\,z''$ because the cone has constant slope. These compact-segment values increase to $2m$ as $S\to\infty$, giving the whole-line equality and showing that no smaller compact-segment bound works. This example does not require extending a geodesic through the cone point.

## Depends on

- [The acceleration equation on a height graph](graph-and-mirror-paths.md)
- [Length by integration of speed](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md) (applied to the normal path and the space tangent on compact segments)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §15F, Lemma 15.20 and Exercise 15.21, p. 131; §15G, Exercise 15.23, Theorem 15.24 and Exercise 15.25, pp. 131–132; hints p. 201. For development of a punctured cone compare Exercise 14.1, p. 118 and hint pp. 199–200.
