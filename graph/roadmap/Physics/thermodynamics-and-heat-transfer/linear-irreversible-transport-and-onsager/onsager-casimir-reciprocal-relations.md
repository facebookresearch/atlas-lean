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
- [Gaussian equilibrium fluctuation–force identity](gaussian-equilibrium-fluctuation-force-identity.md)
- [Short-lag covariance slope under linear regression](short-lag-covariance-slope-under-linear-regression.md)

## Expansion

The Gaussian fluctuation–force identity proves the equal-time moment assumption in the quadratic entropy model. If the covariance obeys the regression law for positive lags and is right-continuous at zero, the short-lag lemma gives the right derivative $C'_{ij}(0^+;\mathbf{B})=-k_B L_{ji}(\mathbf{B})$. The remaining step is to establish the lag-covariance transformation for observables of either time-reversal parity under simultaneous time and field reversal, then compare the right derivatives at $\mathbf{B}$ and $-\mathbf{B}$. See also [Onsager–Casimir reciprocal relations](../../../StatisticalMechanics/nonequilibrium-fluctuation-relations/langevin-fokker-planck-and-linear-response/onsager-casimir-reciprocal-relations.md) for the parallel statistical-mechanics treatment.

## Sources

- L. Onsager, "Reciprocal Relations in Irreversible Processes. I", *Physical Review* 37, 405–426 (1931), [doi.org](https://doi.org/10.1103/PhysRev.37.405).
- L. Onsager, "Reciprocal Relations in Irreversible Processes. II", *Physical Review* 38, 2265–2279 (1931), [doi.org](https://doi.org/10.1103/PhysRev.38.2265).
- H. B. G. Casimir, "On Onsager's Principle of Microscopic Reversibility", *Reviews of Modern Physics* 17, 343–350 (1945), [doi.org](https://doi.org/10.1103/RevModPhys.17.343).
