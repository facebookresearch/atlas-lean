# Equality in the H-theorem forces a Maxwellian

Consider the spatially homogeneous elastic Boltzmann collision operator $Q$ in three
dimensions with a measurable kernel $B:(0,\infty)\times[-1,1]\to[0,\infty)$.
For some finite $C_B\ge0$ and $\gamma\in[0,1]$, assume the cutoff
$\int_{S^2} B(r,k\cdot\sigma)\,d\sigma\le C_B(1+r)^\gamma$ for every $r>0$ and unit vector $k$,
with surface area $d\sigma$ on the unit sphere $S^2$. Assume also that $B(r,\cos\theta)>0$
for Lebesgue-almost every $(r,\theta)\in(0,\infty)\times(0,\pi)$. Use zero collision rate
when the incoming velocities agree.

Let $f:\mathbb R^3\to(0,\infty)$ be measurable with continuous $\log f$. Assume

$$
\int_{\mathbb R^3}(1+|v|)^{2+\gamma}f(v)\,dv<\infty,
\qquad |\log f(v)|\le C(1+|v|^2)
$$

for some finite $C\ge0$ and every $v$. For $v,v_*\in\mathbb R^3$ and $\sigma\in S^2$ put
$v'=(v+v_*+|v-v_*|\sigma)/2$ and $v'_*=(v+v_*-|v-v_*|\sigma)/2$.

The following conditions are equivalent.

1. The entropy dissipation $D(f)=-\int_{\mathbb R^3}Q(f,f)(v)\log f(v)\,dv$ is zero.
2. For every $v,v_*,\sigma$, the logarithm is a collision invariant,

    $$
    \log f(v)+\log f(v_*)=\log f(v')+\log f(v'_*).
    $$

3. There are $\rho>0$, $u\in\mathbb R^3$ and $T>0$ such that for every $v$,

    $$
    f(v)=\rho(2\pi T)^{-3/2}\exp\!\left(-\frac{|v-u|^2}{2T}\right).
    $$

Under these equivalent conditions $Q(f,f)(v)=0$ at every velocity. In units with particle
mass and Boltzmann's constant equal to one, $\rho$ is the mass density, $u$ the mean velocity
and $T$ the temperature of $f$.

**Scope.** Strict positivity excludes zeros of $f$. Integrability excludes a nonnegative
coefficient of $|v|^2$ in the collision invariant $\log f$. Without a support condition
on the kernel, zero dissipation need not force a Maxwellian.

## Depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md), including the scattering rule and angular cutoff.
- [Boltzmann's H-theorem](boltzmann-h-theorem.md), part 3.
- [Hydrodynamic moments](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md), for the velocity integrals only.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Boltzmann's H-theorem](boltzmann-h-theorem.md), for product balance almost everywhere with respect to the weighted collision measure.
- [Full support of the weighted collision measure](support-of-the-weighted-collision-measure.md)
- [Continuous functions equal almost everywhere agree everywhere](../../../MeasureTheory/measures/regular-measures/supports-and-positivity-of-measures/equality-of-continuous-functions-almost-everywhere.md), applied to the two products.
- [Product balance gives a collision invariant for the logarithm](product-balance-and-logarithms.md)
- [Classification of elastic binary collision invariants](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/classification-of-elastic-collision-invariants.md), in the continuous case.
- [Integrability of an exponential with an isotropic quadratic term](integrability-of-isotropic-quadratic-exponentials.md)
- [Hydrodynamic moments of a Maxwellian](hydrodynamic-moments-of-a-maxwellian.md)
- [Maxwellian product balance and stationarity](maxwellian-product-balance.md)

## Expansion

Check the passage from weighted almost-everywhere balance to equality for every collision,
including equal velocities. Verify that the continuous classification, integrability and
moment formulas recover the stated parameters. Check the converse and the scope of the
kernel support assumption.

## Sources

The [original references](README.md#sources) concern the balance, collision invariants
and the Gaussian form. The equivalence under the stated cutoff and support conditions
is derived here.
