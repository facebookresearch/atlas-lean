# The meridian equation at unit speed

Rotate a smooth embedded unit-speed meridian $s\mapsto(r(s),h(s))$, with $r(s)>0$ on an open interval, about the height axis. Let $t\mapsto(s(t),\phi(t))$ describe a unit-speed geodesic on an open interval, with $\phi$ a real lift of longitude. Dots denote $t$-derivatives. With $J=r(s(t))^2\dot\phi(t)$ the constant angular momentum and $r'=dr/ds$, the meridian coordinate satisfies

$$\ddot s=r(s)r'(s)\dot\phi^2,\qquad \dot s^2=1-\frac{J^2}{r(s)^2}.$$

## Depends on

- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md)
- [Testing acceleration in the tangent plane](../embedded-surface-geodesics/tangent-acceleration.md)
- [The signed first integral of the angular equation](signed-angular-momentum-of-a-geodesic.md)

## Proof depends on

- [Testing acceleration in the tangent plane](../embedded-surface-geodesics/tangent-acceleration.md), for the tangential part of the acceleration in the two coordinate directions
- [Reading lengths from a pair of parameters](../smooth-embedded-surface-patches/length-in-parameters.md)

## Expansion

- For a regular profile $u\mapsto(r(u),h(u))$ in a general parameter, with $r>0$, primes denoting $u$-derivatives, $A=r'^2+h'^2>0$ and the chart $X(u,\phi)=(r(u)\cos\phi,r(u)\sin\phi,h(u))$, settle the connection coefficients $\Gamma^u_{uu}=(r'r''+h'h'')/A$, $\Gamma^u_{\phi\phi}=-rr'/A$, $\Gamma^\phi_{u\phi}=\Gamma^\phi_{\phi u}=r'/r$ and the affine geodesic system $\ddot u+(A'/2A)\dot u^2-(rr'/A)\dot\phi^2=0$, $\ddot\phi+2(r'/r)\dot u\dot\phi=0$, stated in the Gallier and Quaintance problem below, with the chart criterion of Robbin and Salamon below.
- For an affine geodesic of speed $v$ and general meridian parameter $u$ recover $v^2=A\dot u^2+r^2\dot\phi^2$, where $A=(dr/du)^2+(dh/du)^2$. In meridian arclength derive $\dot s^2=v^2-J^2/r(s)^2$.
- Establish the bound $|J|\le v r(s(t))$ only at radii visited by the path. For $v>0$ characterize equality by $\dot s=0$. Distinguish a critical parallel from a strict turn: if $J\ne0$ and $r'(s)\ne0$ at equality, test the sign of $\ddot s=r'(s)J^2/r(s)^3$.

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), I, authors’ PDF dated 9 October 2025, §14.3, Problem 14.6, p. 419 (metric), and §16.7, Problem 16.1(i–iii), pp. 475–476, for the coefficients and equations in a general profile parameter (an exercise; the Expansion step above).
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*](https://doi.org/10.1007/978-3-030-46040-2), Springer, Geometry and Computing 12 (2020) (not read; unverified).
- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), lecture notes dated 12 January 2011, §2.3, Lemma 2.20 and Corollary 2.21, p. 96, for the chart criterion.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, PDF dated 23 April 2026, §8.4.1, pp. 327–329, for the embedded profile and coordinates; §8.6, pp. 352–353, equation (69), the two geodesic equations and the equation following (69).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §15A, Lemma 15.2, p. 123, for constant speed and affine rescaling.
