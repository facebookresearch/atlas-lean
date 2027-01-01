# Surface displacement under Hertz pressure

Fix $a,R,E^*>0$. In the frictionless elastic half-space with effective modulus $E^*$ apply the radial pressure

$$
p(\rho)=\frac{2E^*}{\pi R}\sqrt{a^2-\rho^2}\quad(0\le\rho\le a),\qquad p(\rho)=0\quad(\rho>a).
$$

Here $R$ is the radius of curvature of the parabolic profile, and all distances are measured in the contact plane from the centre of the load. The Boussinesq displacement at radius $r$ is

$$
w_p(r)=\begin{cases}
\displaystyle\frac{2a^2-r^2}{2R},&0\le r\le a,\\
\displaystyle\frac{(2a^2-r^2)\arcsin(a/r)+a\sqrt{r^2-a^2}}{\pi R},&r>a.
\end{cases}
$$

The inverse sine is the principal real one.

## Depends on

- [Boussinesq normal surface displacement](boussinesq-normal-surface-displacement.md)
- [Surface response to a flat circular punch](surface-response-to-a-flat-circular-punch.md)

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Expansion

Resolve the pressure into flat-punch increments with radii between zero and $a$. Interchange the radius and surface integrals and evaluate the two parts split at the observation radius. Check the centre directly and the common boundary value at $r=a$.

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=29), Springer (2019), §2.2, p. 6, (2.3)–(2.4), and §2.5.3, pp. 15–16, (2.28)–(2.30), for the interior fit, pressure and exterior displacement; §11.2, p. 324, (11.22)–(11.26), for superposition of circular punches.
- M. Gonzalez and A. M. Cuitiño, [*A nonlocal contact formulation for confined granular systems*](https://web.ics.purdue.edu/~gonza226/papers/GonzalezCuitino2011.pdf#page=4), *J. Mech. Phys. Solids* 60 (2012), §2.1, pp. 335–336, first approximation and (1), for the quadratic displacement on the loaded disc, with radial coordinate $r$.
