# Magnetostatic balance with gravity

Let $U\subseteq\mathbb R^3$ be open. Consider a stationary, inviscid, perfectly conducting fluid at rest. On $U$ take time-independent density $\rho>0$, pressure $p$, gravitational potential $\Phi$ and magnetic induction $B$. Require $\rho$ continuous and $p,\Phi,B$ of class $C^1$. Gravity is $-\nabla\Phi$. Use a constant permeability $\mu_0>0$ and current density $J=\mu_0^{-1}\nabla\times B$.

**Definition.** Magnetostatic equilibrium means that $B$ is solenoidal and the forces balance:

$$
\nabla p=J\times B-\rho\nabla\Phi
$$

at every point of $U$. This defines mechanical equilibrium without choosing a thermodynamic closure or prescribing how $\Phi$ is generated.

## Depends on

- [Momentum balance in ideal MHD](ideal-mhd-dynamics.md)

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §3.1.3, p. 13, (3.11); §3.2.5, p. 19, (3.55) and the accompanying divergence condition.
- C. Armaza, A. Reisenegger and J. A. Valdivia, [*On Magnetic Equilibria in Barotropic Stars*](https://iopscience.iop.org/article/10.1088/0004-637X/802/2/121/pdf), Astrophys. J. 802 (2015), 121, §2, p. 2, (2). Their magnetic force uses Gaussian units; the convention here is Ogilvie's SI one.
