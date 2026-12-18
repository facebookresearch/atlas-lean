# Onsager–Casimir reciprocal relations for linear transport coefficients

Under microscopic time-reversal symmetry and Onsager's regression hypothesis for equilibrium fluctuations in a magnetic field $\mathbf{B}$, the linear transport matrix between fluxes of time-reversal parities $\varepsilon_i \in \{\pm 1\}$ satisfies the Onsager–Casimir reciprocity $L_{ij}(\mathbf{B}) = \varepsilon_i\varepsilon_j L_{ji}(-\mathbf{B})$.

**Theorem (Onsager–Casimir).** Consider a macroscopic thermodynamic system near equilibrium whose $m$ independent extensive state deviations $\alpha = (\alpha_1, \dots, \alpha_m)^\mathsf{T}$ have definite microscopic time-reversal parities $\varepsilon_i \in \{+1, -1\}$ ($\alpha_i \mapsto \varepsilon_i\alpha_i$ under velocity reversal and $\mathbf{B} \mapsto -\mathbf{B}$), with quadratic equilibrium entropy deviation $\Delta S(\alpha) = -\frac{1}{2}\alpha^\mathsf{T} g\,\alpha$ ($g = g^\mathsf{T} \succ 0$), conjugate forces $X_i = \partial(\Delta S)/\partial\alpha_i = -(g\alpha)_i$, fluxes $J_i = \dot\alpha_i$, and linear transport closure $\dot\alpha = L(\mathbf{B}) X = -L(\mathbf{B}) g\,\alpha$.

Assume:

**1. Microscopic time-reversal invariance** of the equilibrium two-time covariance $C_{ij}(\tau; B) = \langle\alpha_i(0)\alpha_j(\tau)\rangle_B$, so that $C_{ij}(\tau; B) = \varepsilon_i\varepsilon_j C_{ji}(\tau; -B)$ for all $\tau \ge 0$.

**2. Equilibrium Gaussian fluctuation covariance:** $\langle \alpha_i(0) X_j(0) \rangle = -k_B\delta_{ij}$.

**3. Onsager's regression hypothesis:** for coarse-grained times $\tau > 0$, the equilibrium covariance obeys the macroscopic linear decay law

$$
\frac{d}{d\tau}\langle \alpha_i(0)\alpha_j(\tau)\rangle_{\mathbf{B}} = \sum_{k=1}^m L_{jk}(\mathbf{B})\langle \alpha_i(0) X_k(\tau)\rangle_{\mathbf{B}}.
$$

Then the linear kinetic matrix satisfies the **Onsager–Casimir reciprocal relations**:

$$
L_{ij}(\mathbf{B}) = \varepsilon_i\varepsilon_j\,L_{ji}(-\mathbf{B}) \qquad (1 \le i, j \le m).
$$

In particular, in the absence of a magnetic field ($\mathbf{B} = \mathbf{0}$) and for state variables of equal time-reversal parity ($\varepsilon_i = \varepsilon_j$, such as energy, mass, and charge densities), $L$ is symmetric: $L_{ij} = L_{ji}$.

## Context

Umbrella frontier theorem of nonequilibrium thermodynamics linking microscopic time-reversal symmetry to symmetry of macroscopic cross-transport coefficients (thermoelectricity, thermodiffusion, anisotropic conduction).

## Depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)

## Proof depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)

## Expansion

Split this umbrella node into three self-contained stages: (1) the Gaussian equilibrium fluctuation identity $\langle \alpha_i X_j \rangle = -k_B\delta_{ij}$ under the Boltzmann weight $\exp(-\alpha^\mathsf{T} g\alpha/(2k_B))$; (2) stationarity plus microscopic time-reversal symmetry yielding $C(\tau; B) = \mathcal{E} C(\tau; -B)^\mathsf{T} \mathcal{E}$ for the lag covariance $C_{ij}(\tau; B) = \langle\alpha_i(0)\alpha_j(\tau)\rangle_B$ with parity matrix $\mathcal{E} = \operatorname{diag}(\varepsilon_i)$; and (3) differentiating the regression law $C(\tau; \mathbf{B}) = C(0)\exp(-\tau g L(\mathbf{B})^\mathsf{T})$ at $\tau = 0^+$ to deduce $L(\mathbf{B}) = \mathcal{E} L(-\mathbf{B})^\mathsf{T} \mathcal{E}$.

## Sources

- L. Onsager, "Reciprocal Relations in Irreversible Processes. I", *Physical Review* 37, 405–426 (1931), [doi.org](https://doi.org/10.1103/PhysRev.37.405).
- L. Onsager, "Reciprocal Relations in Irreversible Processes. II", *Physical Review* 38, 2265–2279 (1931), [doi.org](https://doi.org/10.1103/PhysRev.38.2265).
- H. B. G. Casimir, "On Onsager's Principle of Microscopic Reversibility", *Reviews of Modern Physics* 17, 343–350 (1945), [doi.org](https://doi.org/10.1103/RevModPhys.17.343).
