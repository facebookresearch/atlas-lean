# Traction jump across a viscous interface with surface tension

Let $U\subseteq\mathbb R^3$ be open and let $F:U\to\mathbb R$ be of class $C^2$ with $\nabla F\ne0$ on the interface $S=\{x\in U:F(x)=0\}$. At one instant, two fluids occupy the regions $F<0$ and $F>0$, labelled $-$ and $+$. The unit normal $n=\nabla F/|\nabla F|$ on $S$ points towards $+$.

In each fluid the stress is $\sigma=-p\,\mathrm{Id}+\tau$, with a pressure $p$, a symmetric viscous stress $\tau$ and the identity matrix $\mathrm{Id}$. Both $p$ and $\tau$ are continuous up to $S$ from the side of that fluid. This includes the incompressible Newtonian fluid, $\tau=\mu(\nabla u+(\nabla u)^T)$ with viscosity $\mu>0$ and velocity $u$. Superscripts $\pm$ denote the values on $S$ from each side, and $[A]=A^+-A^-$.

Let the surface tension $\gamma\ge0$ be a $C^1$ function near $S$. Put $P=\mathrm{Id}-n\otimes n$, the projection onto the tangent plane, $\nabla_s=P\nabla$, and $(\operatorname{div}_s A)_i=\sum_{j=1}^3(\nabla_s)_jA_{ij}$ for a matrix field $A$. Let $\kappa$ be the sum of the principal curvatures of $S$ with respect to $n$, positive on a sphere with outward normal. Assume that no fluid crosses the interface, and that the interface has no mass and carries only the isotropic tension $\gamma P$, so that the forces on it balance:

$$
[\sigma]n+\operatorname{div}_s(\gamma P)=0\qquad\text{on }S .
$$

Then on $S$

$$
[\sigma]n=\gamma\kappa n-\nabla_s\gamma .
$$

Equivalently, the normal and the tangential parts of the traction satisfy

$$
p^--p^++n\cdot([\tau]n)=\gamma\kappa,\qquad
P[\tau]n=-\nabla_s\gamma .
$$

## Depends on

- [Regularity on a domain](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Spatial gradient](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md)
- [Cauchy traction](../../elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)
- [Surface divergence](../../../Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/surface-divergence.md), applied to each row
- [Level-set curvature](../../../Geometry/differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/level-set-mean-curvature.md)

## Proof depends on

- [Surface divergence of an isotropic surface tension](surface-divergence-of-an-isotropic-surface-tension.md)

## Expansion

The force balance on the interface is the physical assumption: it is the surface momentum balance with neither surface mass nor excess rheological stress (Manikantan and Squires, 2020, §3.1, (3.6)–(3.7), p. P1-25). A good expansion keeps it as a hypothesis, keeps $n$ directed from minus to plus, and states the vector identity before its two parts.

## Sources

The normal and tangential parts with viscous stresses are derived here.

- Harishankar Manikantan and Todd M. Squires, [*Surfactant dynamics: hidden variables controlling fluid flows*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/surfactant-dynamics-hidden-variables-controlling-fluid-flows/7303EA9FF056B9B0D1EE12EE4D6D3A53), *J. Fluid Mech.* 892 (2020), P1, §3.1, (3.2)–(3.8), pp. P1-25–P1-26: material motion, orientation and surface momentum balance. We set surface mass and excess rheological stress to zero. Symmetry lets us write tractions as column vectors.
- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), sixth edition, Dover reprint (1945), Art. 265, pp. 455–456, Art. 325 (4), p. 573, Art. 326, eqs. (5)–(6), p. 574, and Art. 327 with its capillarity footnote, p. 576: curvature sign for the pressure jump, traction, viscous stresses and matching without capillarity.
