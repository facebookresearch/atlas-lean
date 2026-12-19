# Asymptotic Gaussianity of eigenvector entries of generalized Wigner matrices

For any generalized Wigner matrix, any fixed finite collection of normalized eigenvector projections $\sqrt{N}|\langle \mathbf{q}, \mathbf{u}_{k_1} \rangle|, \dots, \sqrt{N}|\langle \mathbf{q}, \mathbf{u}_{k_m} \rangle|$ along a real unit vector $\mathbf{q} \in \mathbb{R}^N$ has the moments of independent standard Gaussians in the limit, for indices in $\mathbb{T}_N$ (bulk and edge).

Let $H$ be an $N \times N$ generalized Wigner matrix ($N \ge 2$) of symmetry class $\beta \in \{1, 2\}$ satisfying Bourgade–Yau Definition 1.1 (doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$, uniform finite moments, and the non-degenerate $2 \times 2$ real-imaginary covariance bound for $\beta = 2$), and let $(\mathbf{u}_1, \dots, \mathbf{u}_N)$ be an orthonormal eigenbasis of $H$. Fix an integer $m \ge 1$, a real polynomial $P : \mathbb{R}^m \to \mathbb{R}$, and any deterministic unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $(Z_1, \dots, Z_m)$ be i.i.d. standard real normal $\mathcal{N}(0, 1)$ (for $\beta = 1$) or standard complex normal $\mathcal{N}_{\mathbb{C}}(0, 1)$ (for $\beta = 2$, so $\mathbb{E}|Z_j|^2 = 1$; equivalently $\frac{1}{\sqrt{2}}(\mathscr{N}_j^{(1)} + i \mathscr{N}_j^{(2)})$). Then there exist $\delta > 0$ (depending only on the ensemble) and $\varepsilon = \varepsilon(P) > 0$ such that for all sufficiently large $N$, uniformly over all index sets $\{k_1, \dots, k_m\} \subset \mathbb{T}_N := \llbracket 1, N^{1/4} \rrbracket \cup \llbracket N^{1 - \delta}, N - N^{1 - \delta} \rrbracket \cup \llbracket N - N^{1/4}, N \rrbracket$ of size $m$ and all unit vectors $\mathbf{q} \in \mathbb{R}^N$,

$$
\Bigl|\mathbb{E}\Bigl[P\bigl(N|\langle \mathbf{q}, \mathbf{u}_{k_1}\rangle|^2, \dots, N|\langle \mathbf{q}, \mathbf{u}_{k_m}\rangle|^2\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl(|Z_1|^2, \dots, |Z_m|^2\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}.
$$

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Green function comparison theorem for Wigner matrices](../dyson-bm-bulk-and-edge-universality/green-function-comparison-theorem.md)
- [Global relaxation of the eigenvector moment flow by the maximum principle](emf-relaxation/global-relaxation-maximum-principle.md)
- [Bulk relaxation of the eigenvector moment flow at the optimal time](emf-relaxation/bulk-relaxation-at-optimal-time.md)
- [The resolvent control events are overwhelmingly likely](emf-relaxation/resolvent-control-events-are-likely.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](emf-relaxation/uniform-finite-speed-of-propagation.md)

## Expansion

Decompose the asymptotic Gaussianity proof into two stages following Bourgade–Yau (2017), Sections 4–5:

1. **Gaussian-divisible eigenvector normality:** deduce convergence of all polynomial moments of $(N|\langle \mathbf{q}, \mathbf{u}_{k_1}(t)\rangle|^2, \dots, N|\langle \mathbf{q}, \mathbf{u}_{k_m}(t)\rangle|^2)$ to those of $(|Z_1|^2, \dots, |Z_m|^2)$ directly from the EMF relaxation estimate $|f_t(\boldsymbol{\eta}) - 1| \le C N^{-c}$ at $t = N^{-1/4+\delta}$ (Corollary 4.4) or $t = N^{-1+\varepsilon}$ in the bulk (Theorem 7.1).
2. **Removal of the Gaussian component:** transfer eigenvector entry distributions from $H_t$ back to $H_0$ via a four-moment Green function comparison theorem for isotropic resolvent entries $\langle \mathbf{q}, G(z) \mathbf{q}\rangle$ and level repulsion on $\mathbb{T}_N$ (Section 5).

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 1, Theorem 1.2 and Corollary 1.3.
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, Probab. Theory Related Fields 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y), Theorem 1.10 (under four-moment matching).
