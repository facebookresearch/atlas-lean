# Hydrodynamic moments of a Maxwellian

In units where particle mass and Boltzmann's constant are one, fix $\rho>0$, $T>0$
and $u\in\mathbb R^3$. For $v\in\mathbb R^3$ put

$$
M(v)=\rho(2\pi T)^{-3/2}\exp\!\left(-\frac{|v-u|^2}{2T}\right).
$$

The following Lebesgue integrals over velocity space converge absolutely and satisfy

$$
\int_{\mathbb R^3} M(v)\,dv=\rho,\qquad
\int_{\mathbb R^3} vM(v)\,dv=\rho u,\qquad
\int_{\mathbb R^3}|v-u|^2M(v)\,dv=3\rho T.
$$

Thus $\rho$ is the mass density, $u$ the mean velocity and $T$ the temperature.
The first velocity moment is a vector and the centered second moment is a scalar.

## Depends on

- [Maxwellian and hydrodynamic moments](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md), for the velocity integrals only.
- [Integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)

## Proof depends on

- [Gaussian distribution on the real line](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Product of measures with densities](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/products-of-measures-with-densities/pi-with-density.md)
- [Expectation of a real Gaussian coordinate](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/expectation-of-the-real-gaussian-coordinate.md)
- [Variance of a real Gaussian coordinate](../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/variance-of-the-real-gaussian-coordinate.md)

## Expansion

Check the factorization of $M/\rho$ into three normalized Gaussian densities of variance
$T$, absolute integrability of each moment, and the sum of the three centered variances.

## Sources

The [Gaussian convention](README.md#sources) is expressed here in velocity coordinates.
The three moment identities are derived here.
