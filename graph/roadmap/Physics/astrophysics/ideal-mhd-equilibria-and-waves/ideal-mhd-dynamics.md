# Ideal MHD equations for a compressible gas

Use Newtonian magnetohydrodynamics (MHD) in SI units. The gas is compressible, inviscid and perfectly conducting. Omit heat exchange, dissipation, displacement current and bulk electric charge forces. Use a perfect gas: fix the heat-capacity ratio $\gamma>1$ and specific gas constant $R>0$. Let $\mu_0>0$ be the vacuum permeability.

On an open region of $\mathbb R^3$ over an open time interval, take $C^1$ scalar fields of density $\rho>0$, gas pressure $p>0$, temperature $T>0$ and gravitational potential $\Phi$. Let $u$ denote velocity and $B$ magnetic induction, both $C^1$ vector fields. Write $D_t=\partial_t+u\cdot\nabla$, with spatial derivatives at fixed time.

**Definition.** The ideal MHD model uses electric field $E$ and current density $J$ given by

$$
E=-u\times B,\qquad J=\frac{\nabla\times B}{\mu_0}.
$$

A classical solution satisfies mass conservation, momentum balance, induction, the magnetic divergence constraint and adiabatic evolution pointwise:

$$
\begin{aligned}
\partial_t\rho+\nabla\cdot(\rho u)&=0,\\
\rho D_tu&=-\nabla p-\rho\nabla\Phi+J\times B,\\
\partial_t B&=\nabla\times(u\times B),\\
\nabla\cdot B&=0,\\
D_t p&=-\gamma p\,\nabla\cdot u,\qquad p=R\rho T.
\end{aligned}
$$

Here $\Phi$ is an input to the balance, with no gravitational field equation included in this definition.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. I. Ogilvie, [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, pp. 6–9, (2.2), §§2.4–2.8, (2.15), (2.21); pp. 12–15, (3.5), (3.8)–(3.9), (3.11), §3.1.4 and (3.23)–(3.27). We use gas pressure alone, absorb the molecular weight into $R$ and express entropy transport by the pressure equation (2.21).
- F. Wilczyński, D. W. Hughes and E. Kersalé, [*Magnetic buoyancy instability and the anelastic approximation: regime of validity and relationship with compressible and Boussinesq descriptions*](https://www.cambridge.org/core/journals/journal-of-fluid-mechanics/article/magnetic-buoyancy-instability-and-the-anelastic-approximation-regime-of-validity-and-relationship-with-compressible-and-boussinesq-descriptions/2EBC2238601C87C4EEF1AC852454D8BA), J. Fluid Mech. 942 (2022), A46, §2.1, pp. 5–6, (2.1)–(2.5): dimensional balances with gravitational acceleration written here as $-\nabla\Phi$. Their (2.3) expands induction for solenoidal $B$.
