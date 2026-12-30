# Capillary traction at a viscous interface and a free surface

Let $U\subseteq\mathbb R^3$ be open and $I\subseteq\mathbb R$ an open time interval. Take $F:U\times I\to\mathbb R$ of class $C^2$. For every $t\in I$, require $\nabla F\ne0$ on $S_t=\{x\in U:F(x,t)=0\}$. Label the regions $F<0$ and $F>0$ by $-$ and $+$, respectively. Use spatial gradients and choose $n=\nabla F/|\nabla F|$, pointing towards $+$.

In each fluid take continuous positive density, $C^1$ velocity $u$ and continuous pressure $p$, with these regularities extending to the interface from that side. Assume $\partial_t F+u\cdot\nabla F=0$ on $S_t$ for each adjacent fluid. The stress in each fluid is $\sigma=-p\,\mathrm{Id}+\tau$, where $\mathrm{Id}$ denotes the identity matrix and the symmetric viscous stress $\tau$ is continuous up to $S_t$. This includes the incompressible Newtonian model $\tau=\mu(\nabla u+(\nabla u)^T)$ with viscosity $\mu>0$, $(\nabla u)_{ij}=\partial u_i/\partial x_j$ and $\operatorname{div}u=0$.

Let $P=\mathrm{Id}-n\otimes n$ project onto the tangent plane. Use $\nabla_s=P\nabla$ and define

$$
\kappa=\sum_{j=1}^3(\nabla_s)_j n_j,\qquad
(\operatorname{div}_s A)_i=\sum_{j=1}^3(\nabla_s)_j A_{ij}
\quad(i=1,2,3)
$$

for a matrix field $A$. Thus $\kappa$ uses the sum of signed curvatures, positive on an outward-oriented sphere. Let the tension $\gamma\ge0$ be $C^1$ near every interface point. Use $[A]=A^+-A^-$ to denote the jump between one-sided traces. Assume a massless interface carrying only isotropic tension, with surface force balance

$$
[\sigma]n+\operatorname{div}_s(\gamma P)=0
$$

on each $S_t$. Then everywhere on that interface

$$
[\sigma]n=\gamma\kappa n-\nabla_s\gamma,\qquad
p^- -p^+ + n\cdot([\tau]n)=\gamma\kappa.
$$

To model a free surface, replace the plus fluid by a prescribed exterior stress $-p_a\mathrm{Id}$, where $p_a$ is a continuous ambient pressure. The same balance gives

$$
\sigma^-n=-(p_a+\gamma\kappa)n+\nabla_s\gamma.
$$

In particular, for uniform tension the free-surface traction has no tangential component.

## Depends on

- [Regularity on a domain](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Spatial gradient](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Velocity divergence](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/div.md)
- [Cauchy traction](../../elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Surface divergence](../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/surface-divergence.md), applied to each row
- [Level-set curvature](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md)

## Proof depends on

- [Product rule in coordinates](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Differentiating sums](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md)

## Expansion

Take $[\sigma]n+\operatorname{div}_s(\gamma P)=0$ as the physical prerequisite: surface momentum balance with neither surface mass nor excess rheological stress (Manikantan and Squires, 2020, §3.1, (3.6)–(3.7), p. P1-25).

Separate the geometric identity for $\operatorname{div}_s(\gamma P)$ from the consequences of this balance. State the vector traction jump and its normal component, then specialize to the prescribed exterior stress $-p_a\mathrm{Id}$. Keep $n$ directed from minus to plus, $[A]=A^+-A^-$ and $\kappa$ positive on an outward-oriented sphere.

## Sources

The normal component with viscous stresses and the ambient-pressure formula are derived here.

- Harishankar Manikantan and Todd M. Squires, [*Surfactant dynamics: hidden variables controlling fluid flows*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/surfactant-dynamics-hidden-variables-controlling-fluid-flows/7303EA9FF056B9B0D1EE12EE4D6D3A53), *J. Fluid Mech.* 892 (2020), P1, §3.1, (3.2)–(3.8), pp. P1-25–P1-26: material motion, orientation and surface momentum balance. We set surface mass and excess rheological stress to zero. Symmetry lets us write tractions as column vectors.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), sixth edition, Dover reprint (1945), Art. 265, pp. 455–456, Art. 325 (4), p. 573, Art. 326, eqs. (5)–(6), p. 574, and Art. 327 with its capillarity footnote, p. 576: curvature sign for the pressure jump, traction, viscous stresses and matching without capillarity.
