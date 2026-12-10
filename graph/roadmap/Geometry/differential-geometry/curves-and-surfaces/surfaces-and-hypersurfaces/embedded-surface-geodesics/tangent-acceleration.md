# Testing acceleration in the tangent plane

Equip a smooth embedded surface $S\subset\mathbb R^3$ with the Euclidean inner product on each tangent plane. The derivative of a tangent vector field along a curve need not itself be tangent: even a particle travelling freely on $S$ may accelerate in the ambient space. The test for free motion uses the tangent part, with the clock included in the data of the path.

## A transverse field along a closed geodesic

The map $f:\mathbb R^2\to\mathbb R^3$ given by

$$
f(\theta,t)=((1+t^2)\cos\theta,\sin\theta,t)
$$

is a smooth immersion whose image is a submanifold $M$ diffeomorphic to a cylinder. Indeed $\partial f/\partial\theta=(-(1+t^2)\sin\theta,\cos\theta,0)$ and $\partial f/\partial t=(2t\cos\theta,0,1)$ are linearly independent at every point. The map $f$ induces an immersion of $\mathbb R\times\mathbb R/2\pi\mathbb Z$ that is injective, since the last coordinate recovers $t$ and then the first two recover $\theta$ modulo $2\pi$, and proper, since $\|f\|\to\infty$ as $|t|\to\infty$.

Give $M$ the metric induced from $\mathbb R^3$. At a point of the circular waist $t=0$, the coordinate vectors $A=(-\sin\theta,\cos\theta,0)$ and $B=(0,0,1)$ form an orthonormal basis of the tangent plane, the orthogonal of $n=(\cos\theta,\sin\theta,0)$. There $f_{\theta\theta}=-n$, $f_{\theta t}=0$ and $f_{tt}=(2\cos\theta,0,0)$. Projecting these three vectors onto the tangent plane gives, **at the waist**,

$$
\nabla_{\partial_\theta}\partial_\theta=0,\qquad
\nabla_{\partial_\theta}\partial_t=\nabla_{\partial_t}\partial_\theta=0,\qquad
\nabla_{\partial_t}\partial_t=-2\sin\theta\cos\theta\,A.
$$

Thus the waist $\theta\mapsto f(\theta,0)$ is a geodesic of $M$, and the height field $B$ is parallel **along it**.

## Expansion

- Write $P_p$ for orthogonal projection to $T_pS$. For a differentiable tangent field $Y$ along a smooth path $c$, the induced covariant derivative is $D_tY=P_{c(t)}Y'$. Indeed projection preserves the product rule for the tangent inner product; projecting ambient derivatives of two surface fields also preserves their bracket in the torsion identity. Thus it gives the metric, torsion-free connection.
- An affinely parametrised $C^2$ curve on an interval is geodesic exactly when $P_c c''=0$. This condition is pointwise and makes no assumption about extending the interval or choosing a global unit normal.
- In a regular defining equation $F=0$, a geodesic satisfies $c''=-D^2F(c)[c',c']\,\nabla F(c)/|\nabla F(c)|^2$. Differentiating $F(c)=0$ twice determines the normal component of acceleration for *every* surface curve; on a geodesic it determines the entire vector.
- The speed on a connected geodesic interval is constant, since $(|c'|^2)'=2\langle c'',c'\rangle=0$. Zero speed at one time gives the constant path; there is no need to divide by speed.
- For a $C^2$ change of clock $t=h(s)$ on a geodesic, the new tangential acceleration is $h''(s)c'(h(s))$. Exactly the affine clocks preserve the equation on a nonconstant geodesic; a constant path satisfies it for every clock.

Derived here, not stated by the cited sources: two further properties of the cylinder $M$ of the section above.

- Its horizontal sections are ellipses with semiaxes $1+t^2$ and $1$, so $M$ is not a surface of revolution about the vertical axis. The waist is a closed geodesic of unit speed, since $\|A\|=1$. Following the height coordinate through a waist point, with the same initial vector $B$, usually gives a curve with nonzero tangential acceleration: at $\theta=\pi/4$ it is $-A$, perpendicular to $B$. A regular change of clock $t=h(s)$ turns it into $h'(s)^2(-A)+h''(s)B$, whose $A$-component is nonzero, so no reparametrisation makes that coordinate curve a geodesic there.
- The shorter waist arc between two waist points is shortest on $M$. Every point of $M$ has horizontal polar radius $\rho\ge1$. Project to the horizontal plane and then radially onto the unit circle. Along any piecewise smooth competitor, the projected angular speed $|\dot\varphi|$ is at most the surface speed, since the latter has square $\dot\rho^2+\rho^2\dot\varphi^2+\dot t^2$. The map fixes the waist, so the shorter waist arc realises the surface distance. Equality forces $\dot t=0$ on each smooth piece: between waist endpoints a minimiser cannot leave the waist. Opposite points have two shortest arcs; a full traversal is still a geodesic, but it is not shortest between its endpoints.

## Depends on

- [Regular local defining equations](../curvature-of-hypersurfaces/is-local-defining-function.md)
- [The metric, torsion-free connection](../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Pointwise covariant differentiation along a curve](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §2.2.2 and §§2.2.4–2.3, pp. 90–97, and Theorem 2.27, p. 99 (symmetry and metric compatibility of the projected connection); §2.4.1, equations (2.37)–(2.39), p. 104 (projected derivative and decomposition of acceleration).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), §8, Theorem 8.16 and Lemma 8.19, pp. 346–350 (equivalent local tests and affine speed).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §15A, Lemma 15.2, p. 123. See also J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §16.1, Definition 16.4 and discussion, pp. 443–445.
- Frédéric Paulin, [*Groupes et géométries*, M2 AAG, 2026–27, PDF of 10 December 2026](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=362), Exercise E.70, p. 362, and its Schème, pp. 372–373 (the cylinder, its covariant derivatives at the waist, the geodesic waist and the parallel height field).
