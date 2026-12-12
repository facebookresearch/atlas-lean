# Quasistatic Maxwell volume-conductor model for EEG and MEG

In the low-frequency quasistatic approximation of Maxwell's equations, neural primary currents drive ohmic volume return currents governed by an elliptic divergence equation for the electric potential and the Biot–Savart law for the magnetic field.

**Definition.** Let $\Omega \subset \mathbb{R}^3$ be a bounded connected conducting head domain with piecewise-smooth boundary $\partial\Omega$, isotropic electrical conductivity $\sigma : \Omega \to [\sigma_{\min}, \sigma_{\max}]$ ($0 < \sigma_{\min} \le \sigma_{\max} < \infty$) extended by $\sigma = 0$ on $\mathbb{R}^3 \setminus \overline{\Omega}$, and magnetic permeability $\mu_0 > 0$. Given an impressed neural **primary current density** $J^p : \Omega \to \mathbb{R}^3$ compactly supported inside $\Omega$, the **quasistatic volume-conductor model** neglects $\partial E / \partial t$ and $\partial B / \partial t$ in Maxwell's equations ($\nabla \times E = 0$, $\nabla \cdot J = 0$), writing $E = -\nabla V$ for a scalar electric potential $V$ and decomposing the total current density as

$$
J(r) = J^p(r) + J^v(r) = J^p(r) - \sigma(r)\,\nabla V(r) \qquad (r \in \Omega).
$$

The potential $V$ and magnetic field $B : \mathbb{R}^3 \setminus \overline{\Omega} \to \mathbb{R}^3$ satisfy:

$$
\nabla \cdot \bigl(\sigma\,\nabla V\bigr) = \nabla \cdot J^p \quad \text{in } \Omega, \qquad \sigma\,\frac{\partial V}{\partial n} = 0 \quad \text{on } \partial\Omega,
$$

$$
B(r) = \frac{\mu_0}{4\pi}\int_{\Omega} \frac{J(r') \times (r - r')}{\|r - r'\|_2^3}\,dr' \qquad (r \notin \overline{\Omega}).
$$

## Depends on

- [The Biot–Savart law from the vector potential of a steady current](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/biot-savart-law.md)

## Proof depends on

- [The Biot–Savart law from the vector potential of a steady current](../../../Physics/fields-electromagnetism/magnetostatics-and-induction/biot-savart-law.md)

## Sources

- M. Hämäläinen, R. Hari, R. J. Ilmoniemi, J. Knuutila and O. V. Lounasmaa, "Magnetoencephalography — theory, instrumentation, and applications to noninvasive studies of the working human brain", *Reviews of Modern Physics* 65(2) (1993), 413–497, Section IV.A, Equations (1)–(11), [doi:10.1103/RevModPhys.65.413](https://doi.org/10.1103/RevModPhys.65.413).
- J. Sarvas, "Basic mathematical and electromagnetic concepts of the biomagnetic inverse problem", *Physics in Medicine and Biology* 32(1) (1987), 11–22, Section 2, [doi:10.1088/0031-9155/32/1/004](https://doi.org/10.1088/0031-9155/32/1/004).
