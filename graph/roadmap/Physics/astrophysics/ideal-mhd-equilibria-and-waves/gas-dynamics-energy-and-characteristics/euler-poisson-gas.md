# Euler–Poisson equations for a gas

Consider a compressible gas without viscosity or magnetic forces. On an open region of $\mathbb R^3$ and an open time interval let $\rho>0$ denote mass density, $u$ velocity, $p>0$ pressure and $\Phi$ the Newtonian potential. Use $C^1$ fields with continuous second spatial derivatives of $\Phi$. Write $D_t=\partial_t+u\cdot\nabla$ for differentiation along the flow and $G>0$ for Newton's constant.

**Definition.** In the self-gravitating model the gas supplies the source in Poisson's equation. A classical solution satisfies, pointwise,

$$
\begin{aligned}
\partial_t\rho+\nabla\cdot(\rho u)&=0,\\
\rho D_tu&=-\nabla p-\rho\nabla\Phi,\\
\Delta\Phi&=4\pi G\rho.
\end{aligned}
$$

Choose one thermal closure:

- **Adiabatic perfect gas.** Fix the heat-capacity ratio $\gamma>1$. The three balances above and

    $$
    D_tp=-\gamma p\,\nabla\cdot u
    $$

    close the system for $(\rho,u,p,\Phi)$. There is no separate entropy variable or additional pressure prescription.
- **Adiabatic flow with entropy as a variable.** Include a $C^1$ specific entropy $s$ and impose both $D_ts=0$ and $p=P(\rho,s)$. Prescribe $P$ of class $C^1$ on an open set containing the states attained.
- **Barotropic flow.** Set $p=P_b(\rho)$ instead of evolving pressure or entropy. Take $P_b$ of class $C^1$ on an open interval containing the positive densities attained. Two perfect-gas examples are $p=c_T^2\rho$ at fixed temperature, with constant isothermal sound speed $c_T>0$, and $p=K\rho^\gamma$ when all parcels share one entropy, with a single $K>0$ and constant $\gamma>1$.

For stellar oscillations, the **Cowling approximation** keeps the background potential fixed and omits its perturbation instead of solving for the gravitational response to the density perturbation.

## Depends on

- [Spatial divergence](../../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §2.1 on p. 5 and §2.2 on pp. 5–6, (2.2); on p. 7, §§2.4–2.6, (2.7)–(2.8), (2.10), (2.12) and the paragraph after (2.13); §§2.7–2.8, pp. 8–9, (2.14)–(2.16), (2.20)–(2.21) and the cases following (2.22). The pressure and entropy formulations are alternatives.
- P. J. Morrison, T. Andreussi and F. Pegoraro, [*Lagrangian and Dirac constraints for the ideal incompressible fluid and magnetohydrodynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/lagrangian-and-dirac-constraints-for-the-ideal-incompressible-fluid-and-magnetohydrodynamics/356C8BDA44F11A18E14ECB215B256BAD), J. Plasma Phys. 86 (2020), 835860301, §3.1, p. 16, text around (3.11), and §3.3, p. 18, immediately after (3.22). We use the pressure dependence on density and specific entropy and the transport of entropy by each parcel, before imposing incompressibility.
- F. Wilczyński, D. W. Hughes and E. Kersalé, [*Magnetic buoyancy instability and the anelastic approximation: regime of validity and relationship with compressible and Boussinesq descriptions*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/magnetic-buoyancy-instability-and-the-anelastic-approximation-regime-of-validity-and-relationship-with-compressible-and-boussinesq-descriptions/2EBC2238601C87C4EEF1AC852454D8BA), J. Fluid Mech. 942 (2022), A46, §2.1, pp. 5–6, (2.1)–(2.5) and the paragraph below (2.5). We take zero magnetic field and use their pressure closure, not their layer geometry.
- P. D. Mullen, T. Hanawa and C. F. Gammie, [*An Extension of the Athena++ Framework for Fully Conservative Self-gravitating Hydrodynamics*](https://iopscience.iop.org/article/10.3847/1538-4365/abcfbd/pdf), Astrophys. J. Suppl. Ser. 252 (2021), 30, §2.1, p. 2, (1)–(3), (6), for the mechanical balances in momentum variables; §4.1, p. 8, (82) and the following paragraph for the polytropic example with their index $\Gamma=\gamma$. We use only that pressure prescription, not their sheet's modified gravitational source.
- S. Chandrasekhar, [*A General Variational Principle Governing the Radial and the Non-Radial Oscillations of Gaseous Masses*](https://articles.adsabs.harvard.edu/pdf/1964ApJ...139..664C), Astrophys. J. 139 (1964), 664–674, p. 671, paragraph between (45) and (46), for the oscillation version of Cowling's approximation.
- J. M. Stone, T. A. Gardiner, P. Teuben, J. F. Hawley and J. B. Simon, [*Athena: A New Code for Astrophysical MHD*](https://iopscience.iop.org/article/10.1086/588755/pdf), Astrophys. J. Suppl. Ser. 178 (2008), 137–177, §2, p. 138, paragraph following (5), for the barotropic alternative and its isothermal example.
