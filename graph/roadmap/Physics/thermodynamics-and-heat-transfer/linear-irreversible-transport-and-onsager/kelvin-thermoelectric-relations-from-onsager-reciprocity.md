# Kelvin thermoelectric relations from Onsager reciprocity

Applying Onsager symmetry $L_{eq} = L_{qe}$ to coupled electric current $\mathbf{J}_e$ and heat flux $\mathbf{J}_q$ in an isotropic conductor yields Kelvin's second thermoelectric relation $\Pi = T S$, Kelvin's first relation $\tau_T = T\,dS/dT$, and positivity of the open-circuit thermal conductivity.

**Theorem (Kelvin–Onsager).** Consider a one-dimensional or isotropic homogeneous conductor at temperature $T > 0$ and zero magnetic field, with electric current density $\mathbf{J}_e$, heat flux $\mathbf{J}_q$, isothermal electrical conductivity $\sigma > 0$, open-circuit thermal conductivity $\kappa > 0$, Seebeck coefficient (thermopower) $S(T)$, and Peltier coefficient $\Pi(T)$. Take the conjugate thermodynamic forces $\mathbf{X}_e = \mathbf{E}^*/T$ (where $\mathbf{E}^* = -\nabla\tilde\mu_e$ is the effective electrochemical field per unit charge, reducing to the electric field $\mathbf{E}$ at uniform chemical potential) and $\mathbf{X}_q = \nabla(1/T) = -T^{-2}\nabla T$, with local entropy production $\sigma_s = \sum_{i \in \{e,q\}} \mathbf{J}_i\cdot\mathbf{X}_i$ and positive-definite symmetric Onsager closure ($L_{ee} > 0$, $L_{qq} > 0$, $L_{eq} = L_{qe}$, $L_{ee}L_{qq} - L_{eq}^2 > 0$):

$$
\mathbf{J}_e = L_{ee}\mathbf{X}_e + L_{eq}\mathbf{X}_q, \qquad \mathbf{J}_q = L_{qe}\mathbf{X}_e + L_{qq}\mathbf{X}_q.
$$

**1. Transport coefficients and positivity.** Reading off isothermal conductivity ($\nabla T = 0$), Seebeck voltage ($\mathbf{J}_e = \mathbf{0}$), Peltier heat-to-charge ratio ($\nabla T = 0$), and open-circuit thermal conductivity ($\mathbf{J}_e = \mathbf{0}$) gives

$$
\sigma = \frac{L_{ee}}{T} > 0, \qquad S = \frac{L_{eq}}{T L_{ee}}, \qquad \Pi = \frac{L_{qe}}{L_{ee}}, \qquad \kappa = \frac{L_{ee}L_{qq} - L_{eq}L_{qe}}{T^2 L_{ee}} > 0.
$$

**2. Kelvin's second thermoelectric relation.** Onsager symmetry $L_{eq} = L_{qe}$ implies identically

$$
\Pi(T) = T\,S(T).
$$

**3. Kelvin's first relation (Thomson heat).** When $S \in C^1((0, \infty))$, evaluating the local energy balance $-\nabla\cdot(\mathbf{J}_q + \tilde\mu_e\mathbf{J}_e)$ using $\mathbf{J}_q = \Pi\mathbf{J}_e - \kappa\nabla T$ and $\Pi = TS$ identifies the **Thomson coefficient**

$$
\tau_T(T) = \frac{d\Pi}{dT} - S(T) = T\frac{dS}{dT}.
$$

## Context

Classical triumph of Onsager reciprocity, providing the rigorous foundation for William Thomson's (Lord Kelvin's) 1854 thermoelectric identities and underpinning the thermoelectric figure of merit $ZT = \sigma S^2 T / \kappa$.

## Depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)
- [Onsager–Casimir reciprocal relations for linear transport coefficients](onsager-casimir-reciprocal-relations.md)

## Proof depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)
- [Onsager–Casimir reciprocal relations for linear transport coefficients](onsager-casimir-reciprocal-relations.md)

## Expansion

At $\nabla T = 0$, $\mathbf{J}_e = (L_{ee}/T)\mathbf{E}^*$ gives $\sigma = L_{ee}/T$ and $\mathbf{J}_q = (L_{qe}/L_{ee})\mathbf{J}_e$ gives $\Pi = L_{qe}/L_{ee}$. At $\mathbf{J}_e = \mathbf{0}$, $L_{ee}\mathbf{E}^*/T - (L_{eq}/T^2)\nabla T = 0$ gives $\mathbf{E}^* = (L_{eq}/(T L_{ee}))\nabla T$, so $S = L_{eq}/(T L_{ee})$, and substituting $\mathbf{X}_e = -(L_{eq}/L_{ee})\mathbf{X}_q$ into $\mathbf{J}_q$ yields $\kappa = (L_{ee}L_{qq} - L_{eq}L_{qe})/(T^2 L_{ee}) > 0$. Setting $L_{eq} = L_{qe}$ immediately proves $\Pi = TS$. For the Thomson heat, computing $-\nabla\cdot(\Pi\mathbf{J}_e) + \mathbf{J}_e\cdot\mathbf{E}^*$ with $\nabla\cdot\mathbf{J}_e = 0$ and $\mathbf{E}^* = \mathbf{J}_e/\sigma + S\nabla T$ yields $|\mathbf{J}_e|^2/\sigma - (\Pi'(T) - S)\mathbf{J}_e\cdot\nabla T$, giving $\tau_T = \Pi'(T) - S = T S'(T)$.

## Sources

- W. Thomson (Lord Kelvin), "On a Mechanical Theory of Thermo-Electric Currents", *Proceedings of the Royal Society of Edinburgh* 3, 91–98 (1854).
- H. B. Callen, "The Application of Onsager's Reciprocal Relations to Thermoelectric, Thermomagnetic, and Galvanomagnetic Effects", *Physical Review* 73, 1349–1358 (1948), [doi.org](https://doi.org/10.1103/PhysRev.73.1349).
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Section 14.3, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
