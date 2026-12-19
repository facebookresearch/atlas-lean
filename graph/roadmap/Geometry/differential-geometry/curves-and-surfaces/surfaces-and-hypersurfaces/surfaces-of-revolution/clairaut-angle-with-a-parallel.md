# Clairaut’s relation and axial angular momentum

Let $S\subset\mathbb R^3$ be a smooth surface of revolution with axis through the origin in the direction of a unit vector $e$. For an affinely parametrized geodesic $\gamma:I\to S$ on an open interval, the function

$$
t\longmapsto\langle\dot\gamma(t)\times\gamma(t),e\rangle
$$

is constant. The velocity is the first factor of the cross product.

## Depends on

- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md)
- [Cross](../../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross.md)

## Proof depends on

- [Testing acceleration in the tangent plane](../embedded-surface-geodesics/tangent-acceleration.md), for the normal acceleration test and the constant-speed argument
- [Cross self](../../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/cross-self.md)
- [The meridian equation at unit speed](unit-speed-meridian-equation.md), for the local angular equation with an arclength clock
- [The signed first integral of the angular equation](signed-angular-momentum-of-a-geodesic.md)
- [Meridians at zero angular momentum](meridians-at-zero-angular-momentum.md)
- [The angle from the normalised inner product](../../../../euclidean-geometry/angles/euclidean-affine-spaces/unoriented-angles/angles-between-vectors/the-angle-from-the-normalised-inner-product.md)
- [Reading lengths from a pair of parameters](../smooth-embedded-surface-patches/length-in-parameters.md)

## Expansion

- Use the tangent-plane test for an affine geodesic and keep track of its constant speed. For positive speed pass to arclength locally, apply the two coordinate equations and translate the conserved momentum back to the original clock.
- Away from the axis let $r(t)>0$ be the radius, $\phi$ a real lift of longitude and $J=r^2\dot\phi$. Compare the axial quantity above with $-J$ in coordinates with $e$ pointing up.
- For speed $v>0$ let $\alpha(t)\in[0,\pi/2]$ be the smaller of the angles between the velocity and the two opposite unit tangents to the parallel. Establish $r(t)\cos\alpha(t)=|J|/v$ including $J=0$, and contrast this with the signed expression $J/v$ for the direction of increasing longitude. Handle the stationary case without assigning an angle.

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §15A, Lemma 15.2 and Exercise 15.3, pp. 123–124, and hint for 15.3, p. 199, for constant speed and rescaling, and for the computation of the conserved axial quantity in the hint.
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), I, authors’ PDF dated 9 October 2025, §16.7, Problem 16.1(iv), p. 476, for the unit-speed angle exercise, not for the extension to arbitrary positive speed or zero momentum.
