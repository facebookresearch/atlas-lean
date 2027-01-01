# von Zeipel's gravity-darkening and radiative-equilibrium obstruction theorem

In a rigidly rotating barotropic star the radiative flux is proportional to the local effective gravity, so the poles of a rotating star are hotter and brighter than its equator. The same computation shows that, where $4\pi G\rho\neq2\Omega^2$, a rotating radiative envelope without energy sources cannot carry a nonzero flux in strict radiative equilibrium: rotating stars may develop meridional circulation.

Setting: A star rotates rigidly with angular velocity $\Omega$ about the $z$-axis; $\varpi$ is the distance from the axis. The gravitational potential satisfies $\nabla^2\Phi=4\pi G\rho$, the effective potential is $\Phi_{\mathrm{eff}}=\Phi-\frac12\Omega^2\varpi^2$, and hydrostatic equilibrium reads $\nabla P=-\rho\nabla\Phi_{\mathrm{eff}}$. The structure is barotropic with uniform composition on level surfaces, so $P$, $\rho$, $T$ and the opacity $\kappa(\rho,T)$ are functions of $\Phi_{\mathrm{eff}}$ alone. The radiative flux is $\mathbf F=-\frac{4acT^3}{3\kappa\rho}\nabla T$, energy balance is $\nabla\cdot\mathbf F=\rho\varepsilon$, and $g_{\mathrm{eff}}=|\nabla\Phi_{\mathrm{eff}}|$. Assume $\Omega\neq0$ and that $g_{\mathrm{eff}}$ is not constant on any level surface in the region considered.

**Theorem (von Zeipel 1924).**

1. There is a function $f$ of one variable with $\mathbf F=-f(\Phi_{\mathrm{eff}})\nabla\Phi_{\mathrm{eff}}$, namely $f=\frac{4acT^3}{3\kappa\rho}\frac{dT}{d\Phi_{\mathrm{eff}}}$. In particular on the stellar surface $|\mathbf F|\propto g_{\mathrm{eff}}$ and the effective temperature satisfies $T_{\mathrm{eff}}\propto g_{\mathrm{eff}}^{1/4}$.
2. Energy balance requires, on each level surface,

    $$
    \rho\varepsilon=-f'(\Phi_{\mathrm{eff}})\,g_{\mathrm{eff}}^2-f(\Phi_{\mathrm{eff}})\left(4\pi G\rho-2\Omega^2\right).
    $$

3. In a region where $\varepsilon=0$ and $4\pi G\rho\neq2\Omega^2$, this forces $f=0$, so no rigidly rotating barotropic star has a radiative envelope without energy sources in strict radiative equilibrium carrying a nonzero flux.

## Depends on

- [Eddington luminosity](../stellar-energy-transport/eddington-luminosity.md)

## Proof depends on

- [Eddington luminosity](../stellar-energy-transport/eddington-luminosity.md)

## Expansion

1. Prove that hydrostatic equilibrium with rigid rotation implies $\nabla P\parallel\nabla\Phi_{\mathrm{eff}}$, and that a barotropic structure has $P,\rho,T$ constant on level surfaces of $\Phi_{\mathrm{eff}}$.
2. Apply the chain rule to $T=T(\Phi_{\mathrm{eff}})$ to write $\mathbf F=-f(\Phi_{\mathrm{eff}})\nabla\Phi_{\mathrm{eff}}$.
3. Use the Stefan–Boltzmann law $|\mathbf F|=\sigma T_{\mathrm{eff}}^4$ on the surface to obtain $T_{\mathrm{eff}}\propto g_{\mathrm{eff}}^{1/4}$.
4. Compute $\nabla^2\Phi_{\mathrm{eff}}=4\pi G\rho-2\Omega^2$ and expand $\nabla\cdot\mathbf F$.
5. Restrict to a level surface, where $f$, $f'$ and $\rho$ are constant and $g_{\mathrm{eff}}^2$ is not, and conclude $f'=0$ and $f(4\pi G\rho-2\Omega^2)=0$ when $\varepsilon=0$.

## Sources

- H. von Zeipel, "The radiative equilibrium of a rotating system of gaseous masses," Monthly Notices of the Royal Astronomical Society 84 (1924), 665. DOI: 10.1093/mnras/84.9.665. Flux proportional to effective gravity and the radiative-equilibrium condition for rotating stars.
- J.-L. Tassoul, Theory of Rotating Stars, Princeton Series in Astrophysics, Princeton University Press, 1978; Princeton Legacy Library reprint ISBN 978-1-4008-6898-8. Treatment of von Zeipel's theorem and meridional circulation in rotating radiative stars.
