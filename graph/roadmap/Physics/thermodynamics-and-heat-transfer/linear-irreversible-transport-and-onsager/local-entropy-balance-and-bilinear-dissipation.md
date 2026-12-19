# Local entropy balance and bilinear entropy production in multicomponent continua

At an event in a nonreacting fluid with a nonempty finite species family, continuity, the species and internal-energy balances, and the Gibbs relation along trajectories imply the following local entropy balance.

**Theorem.** Fix an event of a nonreacting $K$-component fluid in three-dimensional Euclidean space, $K > 0$. Assume the following fields are differentiable and the stated positivity, sum constraints and balance laws hold at that event. The fields are total density $\rho > 0$, barycentric velocity $\mathbf{u}$, mass fractions $c_\alpha$ ($\sum_{\alpha=1}^K c_\alpha = 1$), diffusive mass fluxes $\mathbf{J}_\alpha$ ($\sum_{\alpha=1}^K \mathbf{J}_\alpha = \mathbf{0}$), heat flux $\mathbf{J}_q$, viscous stress tensor $\boldsymbol{\Pi}$, specific internal energy $u$, specific volume $v = 1/\rho$, positive temperature $T > 0$, pressure $P$, and specific chemical potentials $\mu_\alpha$. Assume the continuum balance laws (zero external body forces):

$$
\rho\frac{Dc_\alpha}{Dt} = -\nabla\cdot\mathbf{J}_\alpha, \qquad \rho\frac{Du}{Dt} = -\nabla\cdot\mathbf{J}_q - P(\nabla\cdot\mathbf{u}) + \boldsymbol{\Pi}:\nabla\mathbf{u},
$$

together with the **local thermodynamic equilibrium** Gibbs relation along fluid trajectories:

$$
T\frac{Ds}{Dt} = \frac{Du}{Dt} + P\frac{Dv}{Dt} - \sum_{\alpha=1}^K \mu_\alpha\frac{Dc_\alpha}{Dt},
$$

where $\rho\frac{Dv}{Dt} = \nabla\cdot\mathbf{u}$ from mass conservation.

Then the entropy density $\rho s$ satisfies the **local entropy balance equation**

$$
\frac{\partial(\rho s)}{\partial t} + \nabla\cdot\left(\rho s\,\mathbf{u} + \mathbf{J}_s\right) = \sigma_s,
$$

with diffusive entropy flux $\mathbf{J}_s$ and **bilinear entropy-production rate** $\sigma_s$ given explicitly by

$$
\mathbf{J}_s = \frac{1}{T}\left(\mathbf{J}_q - \sum_{\alpha=1}^K \mu_\alpha\mathbf{J}_\alpha\right),
$$

$$
\sigma_s = \mathbf{J}_q\cdot\nabla\!\left(\frac{1}{T}\right) - \sum_{\alpha=1}^K \mathbf{J}_\alpha\cdot\nabla\!\left(\frac{\mu_\alpha}{T}\right) + \frac{1}{T}\boldsymbol{\Pi}:\nabla\mathbf{u}.
$$

In this decomposition the heat force is $\nabla(1/T)$ and the species forces are $-\nabla(\mu_\alpha/T)$.

Statement prerequisites:

- [First law along a differentiable curve of states](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md)

Related reading:

- [Fick's first law](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md)
- [Fick's second law from the continuity equation](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-continuity-imply-diffusion.md)

Proof prerequisites:

- [First law along a differentiable curve of states](../../../Chemistry/chemical-thermodynamics/fundamental-relation-of-thermodynamics/first-law.md)

## Sources

- S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter III, Sections 2–3, Eqs. (15)–(23).
- I. Prigogine, *Introduction to Thermodynamics of Irreversible Processes*, 3rd ed. (Interscience, 1967), Chapter III.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 14, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
