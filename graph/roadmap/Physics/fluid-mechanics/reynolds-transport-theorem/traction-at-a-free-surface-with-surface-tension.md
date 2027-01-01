# Traction at a free surface with surface tension

Let $U\subseteq\mathbb R^3$ be open and let $F:U\to\mathbb R$ be of class $C^2$ with $\nabla F\ne0$ on the free surface $S=\{x\in U:F(x)=0\}$. At one instant a fluid occupies the region $F<0$, so the unit normal $n=\nabla F/|\nabla F|$ on $S$ points out of the fluid. The stress in the fluid is $\sigma=-p\,\mathrm{Id}+\tau$, where the pressure $p$ and the symmetric viscous stress $\tau$ are continuous up to $S$ and $\mathrm{Id}$ is the identity matrix. On the other side the stress is prescribed as $-p_a\mathrm{Id}$, with a continuous ambient pressure $p_a:S\to\mathbb R$.

Let the surface tension $\gamma\ge0$ be a $C^1$ function near $S$. Put $P=\mathrm{Id}-n\otimes n$, the projection onto the tangent plane, $\nabla_s=P\nabla$, and $(\operatorname{div}_s A)_i=\sum_{j=1}^3(\nabla_s)_jA_{ij}$ for a matrix field $A$. Let $\kappa$ be the sum of the principal curvatures of $S$ with respect to $n$, positive when the fluid fills a ball. Assume that no fluid crosses the surface, and that the surface has no mass and carries only the isotropic tension $\gamma P$, so that the forces on it balance:

$$
(-p_a\mathrm{Id}-\sigma)n+\operatorname{div}_s(\gamma P)=0\qquad\text{on }S .
$$

Then on $S$

$$
\sigma n=-(p_a+\gamma\kappa)n+\nabla_s\gamma .
$$

Equivalently,

$$
p=p_a+\gamma\kappa+n\cdot(\tau n),\qquad P\tau n=\nabla_s\gamma .
$$

In particular, if $\gamma$ is constant on $S$, the traction at the free surface has no tangential component.

## Depends on

- [Regularity on a domain](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Spatial gradient](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Cauchy traction](../../elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Surface divergence](../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/surface-divergence.md), applied to each row
- [Level-set curvature](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md)

## Proof depends on

- [Traction jump across a viscous interface with surface tension](traction-jump-across-an-interface-with-surface-tension.md), with $-p_a\mathrm{Id}$ as the stress on the plus side
- [Kernel vectors are velocities of local curves in a level set](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/tangent-spaces-of-level-sets/exists-level-set-curve.md), for the case of a tension that is constant on $S$

## Expansion

A good expansion applies the traction jump with the exterior stress $-p_a\mathrm{Id}$, and states the case of uniform tension separately.

## Sources

The ambient-pressure formula is derived here.

- Harishankar Manikantan and Todd M. Squires, [*Surfactant dynamics: hidden variables controlling fluid flows*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/surfactant-dynamics-hidden-variables-controlling-fluid-flows/7303EA9FF056B9B0D1EE12EE4D6D3A53), *J. Fluid Mech.* 892 (2020), P1, §3.1, (3.2)–(3.8), pp. P1-25–P1-26: orientation and surface momentum balance, with surface mass and excess rheological stress set to zero.
