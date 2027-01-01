# The geodesic trace in longitude

Rotate a smooth embedded unit-speed meridian $s\mapsto(r(s),h(s))$, with $r(s)>0$ on an open interval, about the height axis. Let $t\mapsto(s(t),\phi(t))$ describe a unit-speed geodesic on an open interval, with $\phi$ a real lift of longitude. Dots denote $t$-derivatives. Suppose the constant $J=r(s(t))^2\dot\phi(t)$ is nonzero. Then $\phi$ is strictly monotone, and the trace written as $s=s(\phi)$ satisfies

$$\left(\frac{ds}{d\phi}\right)^2=\frac{r(s)^2\bigl(r(s)^2-J^2\bigr)}{J^2}.$$

Longitude here parametrizes the trace, not necessarily by affine time.

## Depends on

- [Smooth regular surface chart](../smooth-embedded-surface-patches/is-surface-chart.md)
- [Testing acceleration in the tangent plane](../embedded-surface-geodesics/tangent-acceleration.md)
- [The signed first integral of the angular equation](signed-angular-momentum-of-a-geodesic.md)

## Proof depends on

- [The meridian equation at unit speed](unit-speed-meridian-equation.md)
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Inverse function theorem on Banach manifolds, bijective form](../../../differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-bijective-mfderiv.md)

## Expansion

Make the passage from angular coordinates to a real lift explicit. Use strict monotonicity for injectivity and $\dot\phi=J/r^2\ne0$ for a differentiable local inverse at each time. Justify the derivative quotient in this parameter. For arbitrary positive affine speed $v$, justify the trace equation with right hand side $r(s)^2(v^2r(s)^2-J^2)/J^2$, using $J$ for that clock.

## Sources

- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, PDF dated 23 April 2026, §8.4.1, pp. 327–329, for the embedded profile and coordinates; §8.6, pp. 352–353, the nonzero-momentum case and change of parameter on p. 353.
