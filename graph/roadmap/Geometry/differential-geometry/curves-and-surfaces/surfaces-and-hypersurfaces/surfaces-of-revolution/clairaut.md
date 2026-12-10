# Geodesic equations and Clairaut’s relation

Rotate a smooth regular meridian $(r(u),h(u))$ with $r>0$. On an angular chart the metric is $A\,du^2+r^2\,d\phi^2$, where $A=r'^2+h'^2>0$. A prime differentiates in $u$, a dot in affine time $t$. The equations below concern geodesics on an interval, not paths that minimise distance between arbitrary endpoints.

## Expansion

- The only connection coefficients that can be nonzero in these coordinates are $\Gamma^u_{uu}=A'/(2A)$, $\Gamma^u_{\phi\phi}=-rr'/A$ and $\Gamma^\phi_{u\phi}=\Gamma^\phi_{\phi u}=r'/r$.
- The affine geodesic system is $\ddot u+(A'/2A)\dot u^2-(rr'/A)\dot\phi^2=0$ and $\ddot\phi+2(r'/r)\dot u\dot\phi=0$. With arclength $s$ along the profile, the first equation reduces to $\ddot s=rr'\dot\phi^2$ with $r'=dr/ds$.
- The angular equation is equivalent to constancy of the signed axial momentum $J=r^2\dot\phi=\langle\dot X,\partial_\phi X\rangle$ along the path. The system also preserves the squared speed $v^2=A\dot u^2+r^2\dot\phi^2$. In arclength coordinates $\dot s^2=v^2-J^2/r^2$.
- For $v>0$, let $\alpha\in[0,\pi/2]$ be the smaller angle with the **parallel line**. Clairaut’s relation is $r\cos\alpha=|J|/v$; using the directed unit tangent of increasing longitude instead gives $J/v$. A stationary path has $v=J=0$ and no velocity angle.
- For $J=0$ the longitude is fixed; in profile arclength the nonstationary solutions are $s=s_0\pm vt$ and conversely these meridians are geodesics. For $J\ne0$ the lifted longitude is strictly monotone. As an equation for the trace, $(ds/d\phi)^2=r^2(v^2r^2-J^2)/J^2$; longitude need not be affine time.
- Along the geodesic $|J|\le v\,r(s(t))$. For $v>0$ equality means $\dot s=0$ at that instant. It does not alone imply reversal of the meridian motion: a whole parallel at a critical radius can have equality throughout. If $J\ne0$ and $r'\ne0$ there, $\ddot s=r'J^2/r^3\ne0$ does give a strict local turn in $s$.

## Depends on

- [Pointwise formula for a metric in coordinates](../../../differentiable-manifolds/riemannian-geometry/spaces-of-riemannian-metrics/metric-in-coordinates-apply.md)
- [Christoffel symbols of a metric on $\mathbb{R}^n$](../../../differentiable-manifolds/riemannian-geometry/levi-civita-connection/christoffel.md)
- [Geodesic velocity curves](../../../differentiable-manifolds/riemannian-geometry/geodesic-flow/is-geodesic-velocity-curve.md)
- [Is First Integral Of Geodesics](../../../differentiable-manifolds/riemannian-geometry/first-integrals-of-the-geodesic-flow/is-first-integral-of-geodesics.md) (the all-time version when the path extends to all real times)

## Sources

- Jean Gallier and Jocelyn Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §14.3, Problem 14.6, p. 419 (metric); §16.7, Problem 16.1(i–iv), pp. 475–476 (coefficients, geodesic tests and first integral). The unsigned angle formula uses speed normalisation and allows zero momentum.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, §8.6, pp. 352–354 (arclength and angular equations). The minimum-radius bound on p. 353 must be restricted to radii visited by the given solution. For example, the unit-speed equator has $|J|=R$ although radii elsewhere on the punctured sphere approach zero.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), v7, §15A, Exercise 15.3, p. 124 (angular form of the integral).
- Joel W. Robbin and Dietmar A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), 12 January 2011, §2.3, Lemma 2.20 and Corollary 2.21, p. 96 (ambient projection and the chart equation).
