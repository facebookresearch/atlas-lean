# Linear phenomenological transport laws and second-law positive semidefiniteness

In the linear near-equilibrium regime where fluxes obey $J_i = \sum_{j=1}^m L_{ij} X_j$, nonnegativity of the bilinear entropy production $\sigma_s = \mathbf{X}^\mathsf{T} L \mathbf{X} \ge 0$ for all forces $\mathbf{X} \in \mathbb{R}^m$ holds iff the symmetric part $\frac{1}{2}(L + L^\mathsf{T})$ is positive semidefinite.

Let $m \ge 1$ be the number of independent scalar (or Cartesian component) irreversible thermodynamic fluxes $\mathbf{J} = (J_1, \dots, J_m)^\mathsf{T} \in \mathbb{R}^m$ and their conjugate thermodynamic forces $\mathbf{X} = (X_1, \dots, X_m)^\mathsf{T} \in \mathbb{R}^m$, with bilinear entropy-production rate $\sigma_s = \sum_{i=1}^m J_i X_i$.

**1. Linear phenomenological closure.** Near equilibrium ($\mathbf{X} = \mathbf{0}$, $\mathbf{J} = \mathbf{0}$), the **linear phenomenological transport law** with real $m\times m$ kinetic (Onsager) matrix $L = (L_{ij})$ is

$$
J_i = \sum_{j=1}^m L_{ij} X_j \qquad (i = 1, \dots, m), \qquad \sigma_s(\mathbf{X}) = \sum_{i,j=1}^m L_{ij} X_i X_j = \mathbf{X}^\mathsf{T} L \mathbf{X}.
$$

**2. Second-law matrix constraints.** Requiring $\sigma_s(\mathbf{X}) \ge 0$ for all $\mathbf{X} \in \mathbb{R}^m$ is equivalent to positive semidefiniteness of the symmetric part $L_{\mathrm{sym}} = \frac{1}{2}(L + L^\mathsf{T}) \succeq 0$. In particular, every diagonal transport coefficient and every off-diagonal cross-coupling pair satisfies

$$
L_{ii} \ge 0 \quad (1 \le i \le m), \qquad \big(L_{ij} + L_{ji}\big)^2 \le 4 L_{ii} L_{jj} \quad (1 \le i, j \le m).
$$

When $L$ is additionally symmetric ($L_{ij} = L_{ji}$), the off-diagonal bound tightens to $L_{ij}^2 \le L_{ii} L_{jj}$. Note that the antisymmetric part $L_{\mathrm{asym}} = \frac{1}{2}(L - L^\mathsf{T})$ (such as Hall or Righi–Leduc transverse transport in a magnetic field) produces zero dissipation ($\mathbf{X}^\mathsf{T} L_{\mathrm{asym}}\mathbf{X} = 0$).

## Context

Abstract linear-algebraic formulation of coupled Fourier, Fick, Ohm, and cross-transport laws near equilibrium; separates dissipative symmetric transport from non-dissipative antisymmetric transport.

## Depends on

- [Local entropy balance and bilinear entropy production in multicomponent continua](local-entropy-balance-and-bilinear-dissipation.md)

## Proof depends on

None.

## Expansion

Because the antisymmetric part $L_{\mathrm{asym}}$ has vanishing quadratic form, $X^\mathsf{T} L X = X^\mathsf{T} L_{\mathrm{sym}} X$. Testing $\mathbf{X} = \mathbf{e}_i$ yields $L_{ii} \ge 0$; restricting $L_{\mathrm{sym}} \succeq 0$ to the $2\times 2$ principal submatrix on coordinates $(i, j)$ gives nonnegative determinant $L_{ii}L_{jj} - \frac{1}{4}(L_{ij} + L_{ji})^2 \ge 0$.

## Sources

- S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter IV, Section 1.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Chapter 14, Section 14.2, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
