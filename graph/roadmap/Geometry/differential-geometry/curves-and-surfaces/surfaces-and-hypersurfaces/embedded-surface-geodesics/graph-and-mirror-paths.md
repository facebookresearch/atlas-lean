# Paths on graphs and in mirrors

On a surface given by a height function, the horizontal projection of a freely moving particle need not be a straight line. Its acceleration follows from two scalar orthogonality tests. A different simplification occurs in a mirror plane: if symmetry fixes the starting point and velocity of a geodesic, it fixes the path, for as long as that solution exists.

## Expansion

- Let $f:U\to\mathbb R$ be smooth on an open $U\subset\mathbb R^2$. For $c=(u,z)$ with $z=f(u)$, normal acceleration means $u''=-z''\nabla f(u)$. Hence $c$ is an affine geodesic exactly when $(1+|\nabla f(u)|^2)u''=-D^2 f(u)[u',u']\nabla f(u)$; then $z''=D^2 f(u)[u',u']/(1+|\nabla f(u)|^2)$.
- A straight segment contained in a smooth surface and traversed at constant speed is geodesic. Conversely, if a unit-speed geodesic is asymptotic throughout (the normal component of its acceleration vanishes), it has zero total acceleration and travels on an affine line.
- For a reflection preserving a smooth embedded surface, reflecting an affine geodesic gives another one. A geodesic starting in the mirror with velocity parallel to the mirror is fixed by reflection, by uniqueness for the smooth graph equation with the same initial position and velocity.
- Where the surface and its symmetry plane intersect transversely, each local intersection arc parametrised by arclength is geodesic. Shoot with the arc's unit tangent: the preceding fixed-path test puts the shot on that one-dimensional section, where unit speed and its initial direction determine the traversal. This does not turn an isolated fixed point or a whole fixed planar patch into a distinguished curve. For example, on $z=x^2+2y^2$ the section $y=0$ is geodesic in arclength, although $(t,0,t^2)$ fails the affine test wherever $t\ne0$.
- If two shortest arcs meet in distinct points $p,q$, their portions from $p$ to $q$ coincide unless $p,q$ are the two endpoints of both arcs. Indeed one can exchange the equal-length portions; if a common tail remains, the resulting arclength minimiser must continue it with the same velocity. The uniqueness used here is for the initial-value problem, not uniqueness of a shortest path between arbitrary endpoints.
- A shortest path between two points of a mirror-symmetric surface cannot change sides of the mirror at two interior crossings. Otherwise reflect the intervening excursion: length is unchanged, but the new shortest traversal would agree with the original before the first change and differ afterwards. In arclength both are smooth geodesics and uniqueness forbids this. Touching the plane is not the same as changing sides.

## Depends on

- [The ambient acceleration test](tangent-acceleration.md)
- [Regularity of shortest subarcs](energy-and-short-arcs.md)

## Proof depends on

- [Smooth implicit graph in tangent-normal coordinates](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md) (take the third orthonormal axis normal to the smooth surface; a smooth defining equation then has nonzero vertical derivative. The implicit graph is smooth by the derivative formula, or by the $C^k$ theorem for every $k$.)
- [Integral Grönwall estimate](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md) (local uniqueness for the graph system in position and velocity)
- [Picard solutions for a Lipschitz right-hand side](../../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md) (cut off the smooth graph system outside a smaller coordinate neighbourhood and restrict to short times)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§15A–B, Exercises 15.4–15.5, Proposition 15.6 (initial-value uniqueness) and Lemma 15.7, pp. 123–126; §15E, Exercises 15.15–15.16, p. 130; hints p. 200.
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §2.3, Corollary 2.21, pp. 96–97, for the chart equation before specialising to a graph; §2.4.1, p. 104, for the acceleration decomposition.
