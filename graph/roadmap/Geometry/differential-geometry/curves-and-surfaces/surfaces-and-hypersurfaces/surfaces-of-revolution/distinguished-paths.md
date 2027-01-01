# Geodesic parallels, helices and returning paths

A meridian is always a geodesic when traversed in arclength. A circle of latitude is always a curvature line, but can fail to be a geodesic. The distinction determines which circles a geodesic can visit and, on some surfaces, whether it returns to its starting point.

## Expansion

- A nonstationary parallel at profile arclength $s_0$, traversed at constant speed, is geodesic exactly when $r'(s_0)=0$: its meridian equation is $r(s_0)r'(s_0)\dot\phi^2=0$. Both maxima and minima qualify. On a sphere of radius $R$ the unit-speed equator has $|J|=R$, although the radii on the punctured meridian have infimum zero.
- If $r\equiv R>0$, unrolling by $(\phi,z)\mapsto(R\phi,z)$ on the angular cover takes geodesics to affine lines and conversely. Their heights and lifted longitudes have independent constant velocities $w,\omega$, with squared speed $w^2+R^2\omega^2$. The nonstationary paths are generators if $\omega=0$, circles if $w=0$, and circular helices otherwise. A whole lap of a geodesic circle does not minimise between its endpoints.
- The [angular parametrization of the ring torus](ring-torus-parametrization.md) gives the radius $B+b\cos\eta$ at profile angle $\eta$ for major and minor radii $B>b>0$. Only its inner and outer equators are geodesic parallels. An affinely parametrised geodesic of speed $v>0$ with $B-b<|J|/v<B+b$ is confined to the outer band $\cos\eta\ge(|J|/v-B)/b$; at either boundary its meridian motion reverses.
- More generally, rotate a regular simple closed meridian of length $L$ entirely off the axis. A nonconstant closed geodesic on the resulting embedded torus is not contractible. If $J=0$ the lifted arclength changes by a nonzero multiple of $L$ over a period. Otherwise the lifted longitude is strictly monotone and changes by a nonzero multiple of $2\pi$. Either change is impossible for the lift of a contractible loop.
- On Tannery’s pear $16a^2r^2=z^2(2a^2-z^2)$, $a>0$, $0<z<\sqrt2\,a$, put $z=\sqrt2\,a\sin(q/2)$, $0<q<\pi$, and $d=a/4$. Then $r=d\sin q$ and the metric is $d^2[(2+\cos q)^2\,dq^2+\sin^2 q\,d\phi^2]$. A maximal unit-speed geodesic with $0<c=|J|/d<1$ oscillates between $q_-=\arcsin c$ and $q_+=\pi-q_-$. Both turns are simple, and the intervening compact band stays away from both excluded poles.
- Between the two turns on the pear, the elapsed length is $2\pi d$ and the absolute longitude advance is $2\pi$. Indeed the respective integrands in increasing $q$ are $d(2+\cos q)\sin q/\sqrt{\sin^2 q-c^2}$ and $c(2+\cos q)/(\sin q\sqrt{\sin^2 q-c^2})$; the terms odd about the equator cancel. In one full oscillation the velocity returns, the longitude winds twice, and the length is $4\pi d=\pi a$ in this scaling. The two monotone legs meet transversely once away from the turns: at equal latitude their longitude difference runs strictly between $0$ and $4\pi$, passing $2\pi$ once.

## Depends on

- [The signed first integral of the angular equation](signed-angular-momentum-of-a-geodesic.md)
- [The meridian equation at unit speed](unit-speed-meridian-equation.md)
- [Meridians at zero angular momentum](meridians-at-zero-angular-momentum.md)
- [The geodesic trace in longitude](geodesic-trace-in-longitude.md)
- [Clairaut’s relation and axial angular momentum](clairaut-angle-with-a-parallel.md)
- [Bending along the two coordinate curves](principal-bends.md)
- [Geodesic velocity curves in Euclidean space](../../../differentiable-manifolds/riemannian-geometry/geodesic-flow/is-geodesic-velocity-curve-vector-space.md) (on the flat cover of the cylinder)
- [The fundamental group of the circle is infinite cyclic](../../../../../Topology/algebraic-topology/homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md) (for the two winding numbers of the torus)

## Proof depends on

- [Angular diffeomorphism for the ring torus](ring-torus-parametrization.md)

## Sources

- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.6, pp. 352–354 (critical parallels, cylinder paths, and the pear in Fig. 19). Paulin gives the length as $2\pi a$ on p. 353. For the pear equation printed there, one oscillation has length $\pi a$ and returns with the same velocity; $2\pi a$ counts two traversals.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), v7, §15A, Exercise 15.1, p. 123; §15B, Exercise 15.8, pp. 126–127 and semisolution p. 200; §18G, p. 160 (wrapping the plane onto a cylinder).
- Jean Gallier and Jocelyn Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §16.7, Problem 16.1(iii–iv), p. 476 (parallel test and conserved quantity).
- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §1.1.4, Example 1.15, p. 10; Reyer Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §6.1, Example 6.8, pp. 79–80 (ring-torus profile used in the band calculation, not a geodesic classification).
