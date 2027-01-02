# Testing acceleration in the tangent plane

Equip a smooth embedded surface $S\subset\mathbb R^3$ with the Euclidean inner product on each tangent plane. The derivative of a tangent vector field along a curve need not itself be tangent: even a particle travelling freely on $S$ may accelerate in the ambient space. The test for free motion uses the tangent part, with the clock included in the data of the path.

## A transverse field along a closed geodesic

The map $f:\mathbb R^2\to\mathbb R^3$ given by

$$
f(\theta,t)=((1+t^2)\cos\theta,\sin\theta,t)
$$

is a smooth immersion whose image is a submanifold $M$ diffeomorphic to a cylinder. Indeed $\partial f/\partial\theta=(-(1+t^2)\sin\theta,\cos\theta,0)$ and $\partial f/\partial t=(2t\cos\theta,0,1)$ are linearly independent at every point. Passing to $(\mathbb R/(2\pi\mathbb Z))\times\mathbb R$ in the coordinates $(\theta,t)$ gives an immersion that is injective, since the last coordinate recovers $t$ and then the first two recover $\theta$ modulo $2\pi$, and proper, since $\|f\|\to\infty$ as $|t|\to\infty$.

Give $M$ the metric induced from $\mathbb R^3$. At a point of the circular waist $t=0$, the coordinate vectors $A=(-\sin\theta,\cos\theta,0)$ and $B=(0,0,1)$ form an orthonormal basis of the tangent plane, the orthogonal of $n=(\cos\theta,\sin\theta,0)$. There $f_{\theta\theta}=-n$, $f_{\theta t}=0$ and $f_{tt}=(2\cos\theta,0,0)$. Projecting these three vectors onto the tangent plane gives, **at the waist**,

$$
\nabla_{\partial_\theta}\partial_\theta=0,\qquad
\nabla_{\partial_\theta}\partial_t=\nabla_{\partial_t}\partial_\theta=0,\qquad
\nabla_{\partial_t}\partial_t=-2\sin\theta\cos\theta\,A.
$$

Thus the waist $\theta\mapsto f(\theta,0)$ is a geodesic of $M$, and the height field $B$ is parallel **along it**.

## Expansion

- Establish $D_tY=P_{c(t)}Y'(t)$ at times where a tangent field $Y$ along a smooth curve is merely differentiable. The projected connection can also be checked directly on surface fields: projection preserves the inner-product product rule and leaves the Lie bracket unchanged when taking the difference of the two ambient directional derivatives in the torsion identity.
- Give the geodesic criterion $P_{c(t)}c''(t)=0$ for $C^2$ curves on an interval, with one-sided derivatives at included endpoints. The criterion is pointwise and needs neither an extension of the curve nor a global unit normal.
- In a neighborhood with regular defining equation $F=0$, differentiate $F(c(t))=0$ twice. For any $C^2$ surface curve this gives the normal component of its acceleration as $-D^2F(c(t))[c'(t),c'(t)]\nabla F(c(t))/|\nabla F(c(t))|^2$, where $D^2F$ is the Hessian bilinear form and $\nabla F$ is the Euclidean gradient. For a geodesic this is the whole acceleration.
- On a connected geodesic interval, use $(|c'|^2)'=2\langle c'',c'\rangle=0$ to show that speed is constant. If it vanishes at one time, the path is constant; no division by speed is required.
- For a $C^2$ clock map $h:J\to I$ between intervals and a geodesic $c:I\to S$, compute the tangential acceleration of $c\circ h$ at $s\in J$ as $h''(s)c'(h(s))$. For nonconstant $c$ the geodesic equation is preserved exactly when $h$ is affine on $J$; for constant $c$ every such clock preserves it.

## Depends on


- [Regular local defining equations](../curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md)
- [The metric, torsion-free connection](../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)
- [Pointwise covariant differentiation along a curve](../../../differentiable-manifolds/riemannian-geometry/covariant-derivatives-along-curves-jacobi-fields/has-covariant-deriv-along.md)
- [Affine tangent plane](../smooth-embedded-surface-patches/affine-tangent-plane.md)
- [The affine orthogonal projection map](../../../../euclidean-geometry/distances-and-projections/orthogonal-projections-onto-affine-subspaces/the-affine-orthogonal-projection-map.md)
- [Acceleration of a space curve](../../plane-and-space-curves/f-ry-milnor-theorem/acceleration.md)

## Proof depends on

- [Tangent-projected differentiation along a curve](tangent-projected-derivative.md)
- [Tangent projection gives Levi-Civita differentiation](projected-derivative-is-levi-civita.md)
- [A geodesic has zero tangential acceleration](geodesic-normal-acceleration-test.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §2.2.2 and §§2.2.4–2.3, pp. 90–97, and Theorem 2.27, p. 99 (symmetry and metric compatibility of the projected connection); §2.4.1, equations (2.37)–(2.39), p. 104 (projected derivative and decomposition of acceleration).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), §8, Theorem 8.16 and Lemma 8.19, pp. 346–350 (equivalent local tests and affine speed).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §15A, Lemma 15.2, p. 123. See also J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §16.1, Definition 16.4 and discussion, pp. 443–445.
- Frédéric Paulin, [*Groupes et géométries*, M2 AAG, 2026–27, PDF of 10 December 2026](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_georiem.pdf#page=362), Exercise E.70, p. 362, and its Schème, pp. 372–373 (the cylinder, its covariant derivatives at the waist, the geodesic waist and the parallel height field).
