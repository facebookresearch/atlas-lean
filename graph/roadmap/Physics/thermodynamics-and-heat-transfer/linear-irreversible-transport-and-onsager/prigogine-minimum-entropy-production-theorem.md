# Prigogine minimum entropy-production theorem for linear stationary states

In a linear irreversible system with constant symmetric positive-definite Onsager matrix $L = L^\mathsf{T} \succ 0$ and fixed forces $X_1, \dots, X_k$, the remaining forces $X_{k+1}, \dots, X_m$ minimize total entropy production $P(\mathbf{X}) = \mathbf{X}^\mathsf{T} L \mathbf{X}$ if and only if the conjugate unconstrained fluxes vanish ($J_{k+1} = \dots = J_m = 0$).

**Theorem (Prigogine).** Let $1 \le k < m$, let $L \in \mathbb{R}^{m\times m}$ be a constant symmetric positive-definite Onsager matrix ($L = L^\mathsf{T} \succ 0$), and define the linear fluxes $J_i(\mathbf{X}) = \sum_{j=1}^m L_{ij} X_j$ and quadratic entropy-production rate

$$
P(\mathbf{X}) = \sum_{i=1}^m J_i(\mathbf{X}) X_i = \sum_{i,j=1}^m L_{ij} X_i X_j = \mathbf{X}^\mathsf{T} L \mathbf{X}.
$$

Fix the first $k$ thermodynamic forces $\mathbf{X}_I = (X_1, \dots, X_k)^\mathsf{T} \in \mathbb{R}^k$ and let $\mathbf{X}_{II} = (X_{k+1}, \dots, X_m)^\mathsf{T}$ vary freely over $\mathbb{R}^{m-k}$.

**1. Variational characterization of the stationary state.** The strictly convex quadratic function $\mathbf{X}_{II} \mapsto P(\mathbf{X}_I, \mathbf{X}_{II})$ has a unique global minimizer $\mathbf{X}_{II}^* \in \mathbb{R}^{m-k}$, characterized equivalently by vanishing of every unconstrained conjugate flux:

$$
\frac{\partial P}{\partial X_i}(\mathbf{X}_I, \mathbf{X}_{II}^*) = 0 \iff J_i(\mathbf{X}_I, \mathbf{X}_{II}^*) = 0 \qquad (i = k + 1, \dots, m).
$$

**2. Explicit Schur-complement minimum.** Partitioning $L$ into blocks $L_{I,I}$, $L_{I,II}$, $L_{II,I} = L_{I,II}^\mathsf{T}$, and $L_{II,II} \succ 0$, the unique minimizer is $\mathbf{X}_{II}^* = -L_{II,II}^{-1} L_{II,I}\mathbf{X}_I$ and the minimum entropy-production rate is the Schur-complement quadratic form

$$
P(\mathbf{X}_I, \mathbf{X}_{II}^*) = \mathbf{X}_I^\mathsf{T}\big(L_{I,I} - L_{I,II} L_{II,II}^{-1} L_{II,I}\big)\mathbf{X}_I \ge 0.
$$

In general, when asymmetry enters the blocks coupling the unconstrained forces ($L_{II,II} \ne L_{II,II}^\mathsf{T}$ or $L_{II,I} \ne L_{I,II}^\mathsf{T}$), the stationarity condition $\partial_{X_i} P = \sum_j (L_{ij} + L_{ji}) X_j = 0$ ($i > k$) need not coincide with $J_i = 0$, showing that Onsager symmetry on the free-force couplings is essential to the theorem.

## Context

Variational characterization of linear nonequilibrium steady states (such as open-circuit thermoelectricity or zero-mass-flux Soret steady states). The principle is strictly limited to the constant-coefficient linear symmetric regime and does not hold generally for nonlinear or state-dependent transport.

## Depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)
- [Onsager–Casimir reciprocal relations for linear transport coefficients](onsager-casimir-reciprocal-relations.md)

## Proof depends on

- [Linear phenomenological transport laws and second-law positive semidefiniteness](linear-phenomenological-transport-and-positive-semidefiniteness.md)

## Expansion

Differentiating $P(\mathbf{X}) = \sum_{a,b} L_{ab} X_a X_b$ with respect to $X_i$ ($i > k$) gives $\frac{\partial P}{\partial X_i} = \sum_b (L_{ib} + L_{bi}) X_b$. Because $L$ is symmetric ($L_{ib} = L_{bi}$), this equals $2\sum_b L_{ib} X_b = 2 J_i(\mathbf{X})$. Because $L \succ 0$, its trailing block $L_{II,II}$ is symmetric positive definite, so $\mathbf{X}_{II} \mapsto P(\mathbf{X}_I, \mathbf{X}_{II})$ is strictly convex and attains its unique global minimum precisely where $\nabla_{\mathbf{X}_{II}} P = 2\mathbf{J}_{II} = \mathbf{0}$.

## Sources

- I. Prigogine, *Étude thermodynamique des phénomènes irréversibles* (Desoer, Liège, 1947).
- S. R. de Groot and P. Mazur, *Non-Equilibrium Thermodynamics* (North-Holland, 1962; Dover, 1984), Chapter V, Section 2.
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*, 2nd ed. (Wiley, 1985), Section 14.6, [Wiley](https://www.wiley.com/en-us/Thermodynamics+and+an+Introduction+to+Thermostatistics%2C+2nd+Edition-p-9780471862567).
