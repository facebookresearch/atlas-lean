# Conservative momentum balance with variable density and forcing

For each component of momentum, advection and contact forces contribute with opposite signs to the outward flux. A body force instead supplies momentum throughout the fluid.

Let $U\subseteq\mathbb R^3$ be open and $I\subseteq\mathbb R$ an open time interval. On $U\times I$ let $\rho>0$ be a scalar density and $u$ a velocity in $\mathbb R^3$, both $C^1$. Let $b:U\times I\to\mathbb R^3$ be continuous, with $\rho b$ the body force per volume. Use a symmetric Cauchy stress $\sigma=-p\,\mathrm{Id}+\tau$, where $p$ is pressure, $\mathrm{Id}$ is the identity matrix and $\tau$ is viscous stress. Assume $p$ and $\tau$ are spatially $C^1$ at every time. The traction on a face with unit normal $n$ is $\sigma n$.

Write $\partial_j=\partial/\partial x_j$ and sum repeated spatial indices from $1$ to $3$. Assume continuity and the material momentum equations throughout $U\times I$:

$$
\partial_t\rho+\partial_j(\rho u_j)=0,\qquad
\rho(\partial_t u_i+u_j\partial_j u_i)=\rho b_i+\partial_j\sigma_{ij}
\quad(i=1,2,3).
$$

Then throughout $U\times I$, for each $i$,

$$
\partial_t(\rho u_i)+\partial_j\Pi_{ij}=\rho b_i,\qquad
\Pi_{ij}=\rho u_i u_j-\sigma_{ij}
=\rho u_i u_j+p\delta_{ij}-\tau_{ij}.
$$

Here $\delta_{ij}$ is $1$ for $i=j$ and $0$ otherwise. Row $i$ of $\Pi$ is the current of momentum component $i$. Setting $\tau=0$ gives the pressure-only Euler flux. No constitutive law for $\tau$ is needed.

## Depends on

- [Regularity on a domain](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Coordinate derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Material derivative](../../thermodynamics-and-heat-transfer/linear-irreversible-transport-and-onsager/entropy-material-deriv.md), applied componentwise
- [Cauchy traction](../../elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Row-wise stress divergence](../../elasticity-and-structures/elasticity-boundary-value-problems/the-weak-bar-problem-and-virtual-work-on-a-box/stress-divergence.md)

## Proof depends on

- [Product rule in coordinates](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Differentiating sums](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md)

## Expansion

The two physical prerequisites have pages of their own, derived from mass conservation and Newton's law on material volumes with the [volume transport formula](reynolds-transport-theorem-volume-form.md) and the [divergence theorem](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md) for the traction: the [local mass balance](local-mass-balance-from-material-volumes.md), classical mass continuity (Lamb, Art. 7 (5), p. 6), and the [local momentum balance](local-momentum-balance-from-material-volumes.md), whose item 2 is the material Cauchy momentum balance (Arts. 5 (1) and 6, p. 3; Art. 323, p. 572; Art. 325 (4), p. 573; Art. 328 (1), p. 576). The [flow Jacobian identity](euler-s-identity-for-the-flow-jacobian.md) underlies the transport formula.

At a fixed time, row $i$ of $\Pi$ is `ControlVolumes.momentumFlux` for component $i$ in three dimensions, applied to $\rho(\cdot,t)$, $u(\cdot,t)$ and $\sigma(\cdot,t)$, whose entry in row $i$ and column $j$ is the $i$-th component of the traction on a face with unit normal $e_j$, as in that definition. No further steps need pages.

## Sources

The forced conservative equation is derived here.

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), sixth edition, Dover reprint (1945), Arts. 5 (1) and 6, p. 3, Art. 7 (5), p. 6, Art. 323, p. 572, Art. 325 (4), p. 573, Art. 326, eqs. (5)–(6), p. 574, and Art. 328 (1), p. 576: material differentiation, force convention $b=(X,Y,Z)$, mass balance, stress signs, traction, the $-p\,\mathrm{Id}$ term and material momentum balance. We put the face index last rather than first.
- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), *J. Plasma Phys.* 82 (2016), 205820301, §4.6, (4.44)–(4.45), p. 26: flux convention without external forcing.
