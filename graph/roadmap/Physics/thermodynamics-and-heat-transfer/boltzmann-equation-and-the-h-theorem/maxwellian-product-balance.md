# Maxwellian product balance and stationarity

Let $B:(0,\infty)\times[-1,1]\to[0,\infty)$ be a measurable elastic collision kernel
satisfying the angular cutoff with exponent $\gamma\in[0,1]$. Thus for some finite $C\ge0$,
every $r>0$ and every unit vector $k$,

$$
\int_{S^2} B(r,k\cdot\sigma)\,d\sigma\le C(1+r)^\gamma.
$$

Here $d\sigma$ is surface area, and the rate is set to zero at zero relative speed.
Let $M(v)=\rho(2\pi T)^{-3/2}\exp(-|v-u|^2/(2T))$ for $\rho,T>0$ and $u\in\mathbb R^3$.

For every pair $v,v_*\in\mathbb R^3$ and every $\sigma\in S^2$, put
$v'=(v+v_*+|v-v_*|\sigma)/2$ and $v'_*=(v+v_*-|v-v_*|\sigma)/2$. Then

$$
M(v)M(v_*)=M(v')M(v'_*).
$$

Consequently the elastic collision integral $Q(M,M)(v)$ converges absolutely and is zero
at every velocity, and the entropy dissipation $D(M)=-\int_{\mathbb R^3} Q(M,M)\log M\,dv$
vanishes. This direction allows kernels that vanish on sets of positive measure.

## Depends on

- [Elastic Boltzmann collision operator](elastic-boltzmann-collision-operator.md)
- [Boltzmann's H-theorem](boltzmann-h-theorem.md), for the definition of dissipation.
- [Maxwellian in velocity coordinates](../../../StatisticalMechanics/kinetic-theory-and-hydrodynamic-limits/boltzmann-theory-and-chapman-enskog/spatially-inhomogeneous-boltzmann-equation.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Elastic scattering](elastic-boltzmann-collision-operator.md), for conservation of total momentum and kinetic energy.

## Expansion

Check conservation of the sum of the two squared distances from $u$ and its use in the
product identity, including $v=v_*$. Verify pointwise cancellation in the collision integral
and the conclusion for $D(M)$.

## Sources

The [equality-case references](README.md#sources) supply the balance and Gaussian forms.
The converse from the Maxwellian formula is derived here.
