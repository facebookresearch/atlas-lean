# Teller's no-binding theorem for Thomas–Fermi theory

For any configuration of $K$ nuclei with charges $Z_j > 0$, the Thomas–Fermi energy is bounded below by the sum of the isolated neutral atomic energies $-c(\gamma) \sum_{j=1}^K Z_j^{7/3}$, so atoms do not bind in Thomas–Fermi theory.

Let $K \ge 1$, fix $\gamma > 0$, nuclear charges $Z_1, \dots, Z_K > 0$, and pairwise distinct nuclear positions $R = (R_1, \dots, R_K) \in (\mathbb{R}^3)^K$. Let $E_\gamma^{\mathrm{TF}}(R, Z)$ denote the infimum of $\mathcal{E}_\gamma^{\mathrm{TF}}(\rho; R, Z)$ over $\rho \in \mathcal{I}$, and let $E_\gamma^{\mathrm{atom}}(Z_j) = E_\gamma^{\mathrm{TF}}(\{R_j\}, Z_j)$ be the single-atom Thomas–Fermi ground energy.

**Theorem (Teller, 1962; Lieb–Simon, 1977).**

1. (Atomic scaling.) Under the mass-and-length rescaling $\rho_{\gamma, Z}(x) = \gamma^{-3} Z^2 \rho_{1,1}(Z^{1/3} x / \gamma)$ (which scales total electron number $\int \rho_{\gamma, Z} = Z \int \rho_{1,1}$), there is a universal constant $c_0 > 0$ ($c_0 \approx 2.21$) independent of $\gamma$ and $Z_j$ such that

$$
E_\gamma^{\mathrm{atom}}(Z_j) = -\frac{c_0}{\gamma}\, Z_j^{7/3}.
$$

2. (No-binding inequality.) For every $K \ge 1$, every set of nuclear charges $Z_1, \dots, Z_K > 0$, and every pairwise distinct nuclear configuration $R \in (\mathbb{R}^3)^K$,

$$
E_\gamma^{\mathrm{TF}}(R, Z) \ge \sum_{j=1}^{K} E_\gamma^{\mathrm{atom}}(Z_j) = -\frac{c_0}{\gamma} \sum_{j=1}^{K} Z_j^{7/3},
$$

and in fact $E_\gamma^{\mathrm{TF}}(R, Z)$ is strictly greater than $\sum_j E_\gamma^{\mathrm{atom}}(Z_j)$ whenever $K \ge 2$ and all $R_j$ are finite.

By strict convexity of $\mathcal{E}_\gamma^{\mathrm{TF}}$, a unique neutral minimizer $\rho^{\mathrm{TF}}$ with $\int \rho^{\mathrm{TF}} = \sum_j Z_j$ exists, and subharmonicity of the Thomas–Fermi potential $\phi(x) = \sum_j Z_j/|x - R_j| - \rho^{\mathrm{TF}} * |\cdot|^{-1}$ shows that nuclear repulsion strictly dominates any electronic energy gain upon bringing nuclei together.

One proof of the strict inequality uses the derivative $\partial E_\gamma^{\mathrm{TF}}/\partial Z_K = \lim_{x \to R_K} \big(\phi(x) - Z_K/|x - R_K|\big)$: by a comparison principle for the Thomas–Fermi equation $\phi$ is strictly increasing in each nuclear charge, so integrating over the last charge from $0$ to $Z_K$ gives an energy difference larger than $E_\gamma^{\mathrm{atom}}(Z_K)$, and induction on $K$ finishes the proof.

## Depends on

- [Thomas–Fermi energy functional](thomas-fermi-energy-functional.md): Thomas–Fermi energy functional $\mathcal{E}_\gamma^{\mathrm{TF}}$

## Proof depends on

- [Thomas–Fermi energy functional](thomas-fermi-energy-functional.md): definition and scaling of $\mathcal{E}_\gamma^{\mathrm{TF}}$

## Sources

- E. Teller, "On the stability of molecules in the Thomas–Fermi theory", *Reviews of Modern Physics* 34 (1962), 627–631, [doi:10.1103/RevModPhys.34.627](https://doi.org/10.1103/RevModPhys.34.627).
- E. H. Lieb and B. Simon, "The Thomas–Fermi theory of atoms, molecules and solids", *Advances in Mathematics* 23 (1977), 22–116, §V, Theorem V.1, [doi:10.1016/0001-8708(77)90108-6](https://doi.org/10.1016/0001-8708%2877%2990108-6).
- E. H. Lieb and R. Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2010, Chapter 7, §7.3 (Stability of Matter via Thomas–Fermi Theory), [doi:10.1017/CBO9780511819681](https://doi.org/10.1017/CBO9780511819681).
