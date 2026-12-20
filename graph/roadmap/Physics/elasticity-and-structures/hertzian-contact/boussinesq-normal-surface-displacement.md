# Boussinesq normal surface displacement

In the homogeneous isotropic linear elastic half-space model with effective modulus $E^*>0$, let $p$ be a nonnegative measurable normal pressure on the surface plane. With compression positive and zero tangential traction, the **Boussinesq surface displacement** at $x\in\mathbb R^2$ is defined by

$$
w_p(x)=\frac{1}{\pi E^*}\int_{\mathbb R^2}\frac{p(y)}{|x-y|}\,d^2y.
$$

Here $|\cdot|$ is Euclidean length, $d^2y$ is area measure and displacement is positive inward. Use the nonnegative integral, with integrand zero at $y=x$; a finite displacement requires a finite integral. For two contacting half-spaces this is the combined normal displacement with the effective modulus of the pair.

## Depends on

- [Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Sources

- V. L. Popov, M. Heß and E. Willert, [*Handbook of Contact Mechanics*](https://depositonce.tu-berlin.de/bitstreams/f8b48423-a130-4e72-b9e7-bd89b8d10233/download#page=19), Springer (2019), §2.2, p. 6, (2.1)–(2.3), for the reduced half-space, point-force kernel, pressure integral and sign conventions.
