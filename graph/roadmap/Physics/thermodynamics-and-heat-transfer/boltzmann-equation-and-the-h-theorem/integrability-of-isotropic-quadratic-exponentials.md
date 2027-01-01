# Integrability of an exponential with an isotropic quadratic term

Let $a,c\in\mathbb R$ and $b\in\mathbb R^3$. The function

$$
g(v)=\exp(a+b\cdot v+c|v|^2)
$$

is integrable with respect to Lebesgue measure on $\mathbb R^3$ if and only if $c<0$.
In particular, $c=0$ is excluded even if $b=0$.

For $c<0$, set $T=-1/(2c)$, $u=Tb$ and
$\rho=(2\pi T)^{3/2}\exp(a+T|b|^2/2)$. Then $T,\rho>0$ and for every $v\in\mathbb R^3$,

$$
g(v)=\rho(2\pi T)^{-3/2}\exp\!\left(-\frac{|v-u|^2}{2T}\right).
$$

## Depends on

- [Integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Maxwellian in velocity coordinates](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md)

## Proof depends on

- [Hydrodynamic moments of a Maxwellian](hydrodynamic-moments-of-a-maxwellian.md), for finite mass.
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md), for translation invariance and positivity on open balls.

## Expansion

Check the constant factor after completing the square and the infinite-mass argument
for $c\ge 0$, including the case of a nonconstant linear exponent.

## Sources

See the [equality-case references](README.md#sources) for the quadratic and Gaussian forms.
The integrability criterion and the conversion of parameters are derived here.
