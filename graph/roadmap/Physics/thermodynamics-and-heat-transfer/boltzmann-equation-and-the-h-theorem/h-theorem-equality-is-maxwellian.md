# Equality in the H-theorem forces a Maxwellian

If a positive velocity density has zero entropy dissipation under a collision kernel that is positive almost everywhere, then it is a Maxwellian $\rho(2\pi T)^{-3/2}\exp(-|v - u|^2/(2T))$, provided its logarithm is regular enough for the classification of collision invariants.

Let $Q$ be the [elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md) with kernel $B$, and suppose $B(r, \cos\theta) > 0$ for almost every $(r, \theta)$ (kernel support). Let $f : \mathbb R^3 \to (0, \infty)$ satisfy the hypotheses of part 3 of [Boltzmann's H-theorem](boltzmann-h-theorem.md), with $\log f$ continuous.

**Statement.** The following are equivalent:

1. $D(f) = 0$;
2. $\log f(v) + \log f(v_*) = \log f(v') + \log f(v'_*)$ for all $v, v_* \in \mathbb R^3$ and $\sigma \in S^2$ ($\log f$ is a collision invariant);
3. $f(v) = \rho\,(2\pi T)^{-3/2}\exp\!\big(-|v - u|^2/(2T)\big)$ for some $\rho > 0$, $u \in \mathbb R^3$, $T > 0$;

and then $Q(f, f) = 0$. Here $\rho$, $u$ and $T$ are the density, mean velocity and temperature (in units with particle mass and Boltzmann constant equal to $1$) of $f$.

Threshold cases: positivity is needed (densities vanishing on open sets are excluded), integrability rules out the affine invariants with nonnegative coefficient of $|v|^2$, and without a kernel-support condition (for example $B = 0$ on a set of angles of positive measure) the conclusion can fail.

## Depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md)
- [Boltzmann's H-theorem for the spatially homogeneous equation](boltzmann-h-theorem.md)

## Proof depends on

- [Boltzmann's H-theorem for the spatially homogeneous equation](boltzmann-h-theorem.md)
- [Classification of elastic binary collision invariants](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/classification-of-elastic-collision-invariants.md)

## Expansion

This node needs pages that state:

1. **From almost-everywhere to everywhere.** Equality in part 3 of the H-theorem gives the functional equation of item 2 for $B\,d\sigma\,dv_*\,dv$-almost every point; continuity of $\log f$ and positivity of $B$ almost everywhere upgrade it to every point.
2. **Classification of collision invariants.** A continuous $\psi : \mathbb R^3 \to \mathbb R$ with $\psi + \psi_* = \psi' + \psi'_*$ for all elastic collisions is $a + b\cdot v + c|v|^2$ (Boltzmann's functional equation; proofs for continuous, and later for measurable, $\psi$ are in the cited review). This is the page [Classification of elastic binary collision invariants](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/classification-of-elastic-collision-invariants.md).
3. **Normalization.** Integrability of $f = e^{a + b\cdot v + c|v|^2}$ forces $c < 0$, and completing the square identifies $\rho$, $u$, $T$ from the moments.
4. **Converse.** For a Maxwellian, $f'f'_* = ff_*$ by conservation of momentum and energy, so $Q(f, f) = 0$ and $D(f) = 0$.

A good expansion makes item 2 its own theorem page and items 1 and 3 lemmas.

## Sources

- C. Villani, *A review of mathematical topics in collisional kinetic theory*, in *Handbook of Mathematical Fluid Dynamics*, Vol. I, North-Holland (2002), [doi:10.1016/S1874-5792(02)80004-0](https://doi.org/10.1016/S1874-5792(02)80004-0) (collision invariants and the equality case of the H-theorem).
- M. Kardar, *Statistical Mechanics I*, MIT OpenCourseWare 8.333, Fall 2013, [Lecture 9, Lecture Note 9 (PDF)](https://ocw.mit.edu/courses/8-333-statistical-mechanics-i-statistical-mechanics-of-particles-fall-2013/resources/lecture-9/), Section III.E, Eqs. (III.50)–(III.52).
