# Stationary energy and shortest subarcs

Fix two endpoints on a smooth embedded surface and the time $[a,b]$, $a<b$, allowed for the journey. Length forgets the clock; the energy $E(c)=\tfrac12\int_a^b |c'|^2\,dt$ does not. Both functionals use Euclidean speed along the surface. Shortestness compares against other paths, while stationarity only tests the first derivative under variations.

## Expansion

- For a smooth surface path $c$ and smooth fixed-endpoint variations with tangent variation field $V$, the first variation is $\delta E=-\int_a^b\langle c'',V\rangle\,dt$. The boundary term vanishes because $V(a)=V(b)=0$.
- Energy is stationary exactly for affine geodesics, including the constant path when the endpoints agree. If acceleration has a nonzero tangent component, a tangent test field supported in one chart around such a time gives a variation with nonzero first derivative: vary the chart coordinates in the test direction and leave the path fixed outside the support.
- For a regular smooth path, $\delta L=-\int_a^b\langle(c'/|c'|)',V\rangle\,dt$. Thus length is stationary exactly when the arclength traversal is geodesic. A regular change of speed preserves this length test, but at constant positive speed $v$ the two tests satisfy $\delta E=v\,\delta L$. The length derivative used here is not a test at a stationary particle.
- Among finite piecewise $C^1$ paths on the fixed time interval, $L^2\le 2(b-a)E$, with equality exactly for constant speed almost everywhere. Consequently a shortest traversal at constant speed also minimises energy.
- A finite piecewise $C^1$ surface path is locally shortest and parametrised proportionally to arclength (that is, accumulated arclength increases linearly with time) if and only if it locally minimises fixed-time energy, equivalently if and only if it is a smooth affine geodesic. Here *locally* means that around each time every sufficiently short subinterval minimises between its endpoints against paths in the surface, not just against small perturbations of the original path.
- Fixed-endpoint stationarity on a long interval does not imply shortestness there. On the unit cylinder the path $(\cos t,\sin t,t)$ for $0\le t\le2\pi$ has normal acceleration, but its length is $2\pi\sqrt2$; a vertical segment joins the same endpoints in length $2\pi$.

For the short-arc direction there is a direct comparison in the embedding. In a small graph patch with bounded second derivatives, Taylor's formula bounds the normal component of a chord $y-x$ by $C|y-x|^2$, uniformly on a smaller patch. Take a geodesic $c$ there, a competitor $d$ with the same endpoints, and $W=d-c$. Integration by parts gives $2(E(d)-E(c))=\int |W'|^2-2\int\langle c'',W\rangle$. Since $c''$ is normal and bounded, the last term in absolute value is at most $C'\int |W|^2\le C'(b-a)^2\int |W'|^2$. On a short interval this proves energy minimality in the patch. Any competitor no longer than the arc stays there after shrinking the interval: its distance in space from the starting point never exceeds its length. A shorter competitor would give lower energy in a nearly constant-speed clock (use the strictly increasing clock proportional to the integral of $|d'|+\epsilon$ and let $\epsilon\downarrow0$). The comparison is uniform for starts in a smaller patch and bounded geodesic speeds. In the converse direction, test fixed-time minimisation in a chart, allowing variations across the joints. The weak Euler–Lagrange equation says that the derivative of the momentum $g(c)c'$ is the position derivative of the energy integrand. The latter is piecewise continuous, so the momentum is continuous, with no jump at a joint. Since $g$ is invertible, $c'$ is continuous; the same equation now gives continuously differentiable momentum, the classical geodesic equation, and then smoothness.

## Depends on

- [The ambient acceleration test](tangent-acceleration.md)
- [Length of a continuously differentiable curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Distance as an infimum of integrated speeds](../../../differentiable-manifolds/finsler-metrics/edist.md) (use the reversible norm induced from Euclidean space; a finite piecewise smooth joining can be flattened at its joints)

## Proof depends on

- [A smooth graph from an implicit equation](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md) (choose the vertical axis normal at the centre and shrink the smooth graph to bound its second derivatives)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §§2.2.2–2.2.4, pp. 90–94, especially Theorem 2.17 (smooth fixed-endpoint variations, including the constant critical point).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), Theorem 8.16, Lemmas 8.17–8.19, pp. 346–351 (short piecewise $C^1$ competitors, regularity and normal acceleration; the energy here has a factor of one half).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§15E and 18B, pp. 128–130, 150–151; Exercise 15.13 and hint, pp. 129, 200 (a longer geodesic need not minimise).
