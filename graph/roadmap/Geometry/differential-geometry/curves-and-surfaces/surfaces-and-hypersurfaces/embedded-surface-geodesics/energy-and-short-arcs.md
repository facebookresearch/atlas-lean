# Stationary energy and shortest subarcs

Fix two endpoints on a smooth embedded surface and the time $[a,b]$, $a<b$, allowed for the journey. Length forgets the clock; the energy $E(c)=\tfrac12\int_a^b |c'|^2\,dt$ does not. Both functionals use Euclidean speed along the surface. Shortestness compares against other paths, while stationarity only tests the first derivative under variations.

## Expansion

- Show that fixed-endpoint length stationarity is invariant under a smooth, orientation-preserving change of parameter with smooth inverse. Deduce that a regular path is stationary for length exactly when its unit-speed arclength traversal is geodesic. The regular length derivative does not test a constant path.
- For continuous paths that are $C^1$ on the closed pieces of a finite partition, show that $L^2\le 2(b-a)E$, with equality precisely when the speed is constant almost everywhere. Deduce that a length-minimizing path run at constant speed minimizes energy on the fixed time interval.
- For this same piecewise $C^1$ path class, establish the equivalence between local length minimization with accumulated arclength linear in time, local fixed-time energy minimization, and being a smooth affine geodesic. Here local minimization means that around every time, every sufficiently short subinterval minimizes among paths in the surface with the same endpoints, not merely among small variations of the original path.
- For the direct short-arc comparison, use Taylor's formula on a graph patch with bounded second derivatives to bound the normal projection of $y-x$ at $x$ by $C|y-x|^2$, uniformly on a smaller patch. For a geodesic $c$ and a competitor $d$ with the same endpoints in the patch, put $W=d-c$. Integrate by parts to obtain $2(E(d)-E(c))=\int_a^b |W'|^2\,dt-2\int_a^b\langle c'',W\rangle\,dt$. Normality and boundedness of $c''$ bound the absolute value of the second term by $C'\int_a^b |W|^2\,dt\le C'(b-a)^2\int_a^b |W'|^2\,dt$. Use this estimate to prove energy minimality for short intervals. By shortening the interval, keep any competitor no longer than the arc in the patch: its distance from the starting point is at most its length. To rule out a shorter competitor, use a strictly increasing clock proportional to the accumulated integral of $|d'|+\epsilon$, and let $\epsilon$ decrease to zero to obtain energy approaching that of a constant-speed traversal. Make the comparison uniform for starting points in a smaller patch and bounded geodesic speeds.
- For the converse, vary a fixed-time minimizer in chart coordinates across the joints. The weak Euler–Lagrange equation identifies the derivative of the momentum $g(u)u'$ with the position derivative of the energy integrand, where $u$ is the coordinate path and $g$ is the matrix of the induced metric. The right-hand side is piecewise continuous, so the momentum has no jump. Invertibility of $g$ then gives continuity of $u'$. The equation now gives continuously differentiable momentum, the classical geodesic equation, and smoothness.
- On the unit cylinder $x^2+y^2=1$, verify that $t\mapsto(\cos t,\sin t,t)$ on $[0,2\pi]$ has normal acceleration and is stationary for energy, yet its length $2\pi\sqrt{2}$ exceeds the length $2\pi$ of the vertical segment with the same endpoints.

## Depends on

- [The ambient acceleration test](tangent-acceleration.md)
- [Length of a continuously differentiable curve](../../../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md)
- [Distance as an infimum of integrated speeds](../../../differentiable-manifolds/finsler-metrics/edist.md) (use the reversible norm induced from Euclidean space; a finite piecewise smooth joining can be flattened at its joints)

## Proof depends on


- [A smooth graph from an implicit equation](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md) (choose the vertical axis normal at the centre and shrink the smooth graph to bound its second derivatives)
- [First variation of fixed-endpoint energy](fixed-endpoint-energy-variation.md)
- [Stationary energy characterizes affine geodesics](stationary-energy-affine-geodesic.md)
- [First variation of length at a regular path](fixed-endpoint-length-variation.md)

## Sources

- J. W. Robbin and D. A. Salamon, [*Introduction to Differential Geometry*, 12 January 2011](https://web.archive.org/web/20120526142843id_/http://www.math.ethz.ch:80/~salamon/PREPRINTS/diffgeo.pdf), §§2.2.2–2.2.4, pp. 90–94, especially Theorem 2.17 (smooth fixed-endpoint variations, including the constant critical point).
- F. Paulin, [*Introduction topologique à la géométrie*, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), Theorem 8.16, Lemmas 8.17–8.19, pp. 346–351 (short piecewise $C^1$ competitors, regularity and normal acceleration; the energy here has a factor of one half).
- A. Petrunin and S. Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§15E and 18B, pp. 128–130, 150–151; Exercise 15.13 and hint, pp. 129, 200 (a longer geodesic need not minimise).
