# Equality in the H-theorem forces a Maxwellian

Let $Q$ be the [elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md) with kernel $B$, and suppose $B(r, \cos\theta) > 0$ for almost every $(r, \theta)$ (kernel support). Let $f : \mathbb R^3 \to (0, \infty)$ satisfy the hypotheses of part 3 of [Boltzmann's H-theorem](boltzmann-h-theorem.md), with $\log f$ continuous.

**Statement.** The following are equivalent:

1. $D(f) = 0$;
2. $\log f(v) + \log f(v_*) = \log f(v') + \log f(v'_*)$ for all $v, v_* \in \mathbb R^3$ and $\sigma \in S^2$ ($\log f$ is a collision invariant);
3. $f(v) = \rho\,(2\pi T)^{-3/2}\exp\!\big(-|v - u|^2/(2T)\big)$ for some $\rho > 0$, $u \in \mathbb R^3$, $T > 0$;

and then $Q(f, f) = 0$. Here $\rho$, $u$ and $T$ are the density, mean velocity and temperature (in units with particle mass and Boltzmann constant equal to $1$) of $f$.

The positive-density hypothesis excludes zeros of $f$. Integrability rules out a nonnegative quadratic coefficient in the collision invariant $\log f$. The implication from zero dissipation to a Maxwellian need not hold without a support condition on the kernel.

## Depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md), for the scattering rule, kernel and cutoff assumption.
- [Boltzmann's H-theorem for the spatially homogeneous equation](boltzmann-h-theorem.md), for the hypotheses, dissipation and equality criterion in part 3.
- [Spatially inhomogeneous Boltzmann equation and hydrodynamic moments](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md), for the velocity integrals defining density $\rho$, mean velocity $u$ and temperature $T$ only, not the transport equation.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Continuous functions equal almost everywhere agree everywhere](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md), applied to the two products on the collision space.
- [Product balance gives a collision invariant for the logarithm](product-balance-and-logarithms.md)
- [Classification of elastic binary collision invariants](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/classification-of-elastic-collision-invariants.md), in the continuous case.
- Positivity of the weighted collision measure on nonempty open sets under the kernel hypothesis.
- Integrability and the mass, first moment and centered second moment of an exponential of an isotropic quadratic polynomial.
- Conservation of total momentum and kinetic energy for the elastic scattering rule above.

## Expansion

- The convention for the scattering angle on the diagonal $v=v_*$.
- Positivity of the weighted collision measure on every nonempty open set of collision parameters.
- The condition on the quadratic coefficient for integrability of the exponential.
- The mass, first moment and centred second moment of the Gaussian.
- The converse for a Maxwellian: product balance, zero dissipation and $Q(f,f)=0$.

## Sources

- Mehran Kardar, [*Statistical Mechanics I: Statistical Mechanics of Particles*, Lecture 9](https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/ce250b44390106351cb97aafb0060ca7_MIT8_333F13_Lec9.pdf), MIT OpenCourseWare 8.333, Fall 2013, §III.F, pp. 59–60, equations (III.50)–(III.52) for the balance and the form of the logarithm, and (III.56) for the Gaussian in momentum coordinates.
- C. Villani, *A review of mathematical topics in collisional kinetic theory*, in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland (2002), [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0), for collision invariants, Chapter 1, §2.3, equation (43) and the following statement (not read; unverified).
