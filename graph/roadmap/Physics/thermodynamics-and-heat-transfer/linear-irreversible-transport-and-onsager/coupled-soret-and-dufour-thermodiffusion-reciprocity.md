# Soret–Dufour thermodiffusion reciprocity in a binary mixture

In an isotropic binary mixture driven by thermal gradient $\mathbf{X}_q = \nabla(1/T)$ and chemical-potential gradient $\mathbf{X}_1 = -\nabla((\mu_1 - \mu_2)/T)$ at zero magnetic field, Onsager symmetry $L_{q1} = L_{1q}$ equates the Dufour and Soret cross-coefficients and bounds $L_{q1}^2 \le L_{qq} L_{11}$.

**Theorem.** Consider an isotropic non-reacting binary fluid mixture (components $1, 2$ with mass fractions $c_1 + c_2 = 1$ and diffusive fluxes $\mathbf{J}_2 = -\mathbf{J}_1$) at zero magnetic field, driven by the two independent conjugate thermodynamic forces $\mathbf{X}_q = \nabla(1/T)$ and $\mathbf{X}_1 = -\nabla\big((\mu_1 - \mu_2)/T\big)$ ($T > 0$) with local entropy production $\sigma_s = \sum_{i \in \{q,1\}} \mathbf{J}_i\cdot\mathbf{X}_i$. Suppose the fluxes obey the coupled linear phenomenological laws

$$
\mathbf{J}_q = L_{qq}\,\mathbf{X}_q + L_{q1}\,\mathbf{X}_1, \qquad \mathbf{J}_1 = L_{1q}\,\mathbf{X}_q + L_{11}\,\mathbf{X}_1,
$$

satisfying second-law positive semidefiniteness and Onsager reciprocity ($L_{q1} = L_{1q}$).

**1. Reduced heat flux and dissipation bounds.** Let $h_1, h_2$ be the partial specific enthalpies and define the reduced heat flux $\mathbf{J}_q' = \mathbf{J}_q - (h_1 - h_2)\mathbf{J}_1$. Under uniform pressure ($\nabla P = \mathbf{0}$), the Gibbs–Duhem relation rewrites the entropy production identically as $\sigma_s = J_q'\cdot X_q + J_1\cdot X_1'$ with isothermal chemical force $\mathbf{X}_1' = -\frac{\mu_{11}^c}{T(1 - c_1)}\nabla c_1$, where $\mu_{11}^c = (\partial\mu_1/\partial c_1)_{T,P} > 0$ and $0 < c_1 < 1$. Under the basis change $(\mathbf{J}_q', \mathbf{J}_1) = M(\mathbf{J}_q, \mathbf{J}_1)$ with upper-triangular shear matrix $M$ (diagonal $1$, upper entry $-(h_1 - h_2)$), the transformed kinetic matrix $L' = M L M^\mathsf{T}$ remains symmetric ($L'_{q1} = L'_{1q}$) and positive semidefinite:

$$
L'_{qq} \ge 0, \qquad L'_{11} \ge 0, \qquad (L'_{q1})^2 = (L'_{1q})^2 \le L'_{qq} L'_{11}.
$$

**2. Equality of Soret and Dufour transport coefficients.** Expressing $\mathbf{J}_1$ and $\mathbf{J}_q'$ in terms of $(\nabla T, \nabla c_1)$ at uniform pressure defines the mutual diffusivity $D$, thermal-diffusion (Soret) coefficient $D_T$, thermal conductivity $\kappa$, and Dufour coefficient $D''$ via

$$
\mathbf{J}_1 = -\rho D\nabla c_1 - \rho c_1(1 - c_1)D_T\nabla T, \qquad \mathbf{J}_q' = -\kappa\nabla T - \rho c_1 \mu_{11}^c T D''\nabla c_1,
$$

where $D_T = L'_{1q}/(\rho c_1(1 - c_1)T^2)$ and $D'' = L'_{q1}/(\rho c_1(1 - c_1)T^2)$ (with $\rho > 0$ total density). Onsager symmetry $L'_{q1} = L'_{1q}$ therefore implies exact equality of the Dufour and thermal-diffusion coefficients: $D'' = D_T$.

## Context

Direct binary-mixture application of Onsager reciprocity tying Fick's diffusion law and Fourier's heat-conduction law into a coupled linear transport system.

## Depends on

- [Local entropy balance and bilinear entropy production in multicomponent continua](local-entropy-balance-and-bilinear-dissipation.md)
- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)
- [Onsager–Casimir reciprocal relations for linear transport coefficients](onsager-casimir-reciprocal-relations.md)
- [Fick's first law](../../../Analysis/partial-differential-equations/parabolic-equations/heat-equation/fick-diffusion/fick-flux.md)

## Proof depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)
- [Onsager–Casimir reciprocal relations for linear transport coefficients](onsager-casimir-reciprocal-relations.md)

## Expansion

Energy and mass densities are both even under microscopic time reversal ($\varepsilon_q = \varepsilon_1 = +1$), so Onsager reciprocity at $\mathbf{B} = \mathbf{0}$ gives $L_{q1} = L_{1q}$, and positive semidefiniteness of the symmetric $2\times 2$ matrix gives $L_{qq}, L_{11} \ge 0$ and $L_{q1}^2 \le L_{qq}L_{11}$. Performing the linear congruence change of flux basis $(\mathbf{J}_q', \mathbf{J}_1) = M(\mathbf{J}_q, \mathbf{J}_1)$ with upper-triangular shear matrix $M$ (off-diagonal entry $-(h_1 - h_2)$) preserves the entropy production and symmetry of $L' = M L M^\mathsf{T}$, equating $D'' = D_T$.

## Sources

- S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter XI, Sections 2 and 7.
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Section 59, pp. 230–233.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Section 14.4, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
