# Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow

The **Dyson eigenvector flow** is the coupled Itô diffusion on $O(N)$ or $U(N)$ driven by matrix Brownian motion, and the **Bourgade–Yau eigenvector moment flow** is the associated multi-particle jump generator on $\Omega_n$ with jump rates $c_{ij}(t) = (N(\lambda_i(t) - \lambda_j(t))^2)^{-1}$.

Fix an integer $N \ge 2$, symmetry parameter $\beta \in \{1, 2\}$, and a real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) matrix Brownian motion $H(t) = H(0) + B(t)$ with simple eigenvalues $\lambda_1(t) < \dots < \lambda_N(t)$ for $t > 0$ and orthonormal eigenvectors $(\mathbf{u}_1(t), \dots, \mathbf{u}_N(t))$.

1. **Dyson eigenvector flow (Bourgade–Yau, Section 2, Definition 2.2):** For $\beta = 1$, conditioned on the eigenvalue trajectory $(\lambda(t))_{t \ge 0}$, the **Dyson eigenvector flow** is defined as the coupled Itô SDE on the orthogonal group $O(N)$:

    $$
    d\mathbf{u}_k(t) = \frac{1}{\sqrt{N}} \sum_{j \ne k} \frac{dW_{kj}(t)}{\lambda_k(t) - \lambda_j(t)}\, \mathbf{u}_j(t) - \frac{1}{2N} \sum_{j \ne k} \frac{dt}{(\lambda_k(t) - \lambda_j(t))^2}\, \mathbf{u}_k(t),
    $$

    where $(W_{kj})_{k < j}$ are independent standard real Brownian motions extended symmetrically by $W_{jk} = W_{kj}$ (with the analogous Hermitian-noise Itô SDE on $U(N)$ for $\beta = 2$).

2. **Eigenvector moment flow (EMF) (Bourgade–Yau, Section 3, equations (3.3)–(3.5)):** Fix a deterministic real unit vector $\mathbf{q} \in \mathbb{R}^N$ and an integer number of particles $n \ge 1$. A **particle configuration** is a tuple $\boldsymbol{\eta} = (\eta_1, \dots, \eta_N) \in \mathbb{Z}_{\ge 0}^N$ with $\sum_{k=1}^N \eta_k = n$. Set $z_k(t) := \sqrt{N}\langle \mathbf{q}, \mathbf{u}_k(t)\rangle$ and define the normalized conditional moment observable

    $$
    f_t(\boldsymbol{\eta}) := \frac{1}{\mathcal{M}(\boldsymbol{\eta})} \, \mathbb{E}\!\left[\prod_{k=1}^N z_k(t)^{2\eta_k} \,\middle|\, \boldsymbol{\lambda}\right], \qquad \mathcal{M}(\boldsymbol{\eta}) := \prod_{k=1}^N (2\eta_k - 1)!!,
    $$

    for $\beta = 1$ with $(-1)!! := 1$ (for $\beta = 2$, $z_k^{2\eta_k}$ is replaced by $|z_k|^{2\eta_k}$ and Bourgade–Yau equation (3.4) normalizes by $\mathcal{M}(\boldsymbol{\eta}) := \prod_{k=1}^N 2^{\eta_k} \eta_k!$ corresponding to $\sqrt{2N}\langle \mathbf{q}, \mathbf{u}_k \rangle \sim \mathscr{N}_1 + i\mathscr{N}_2$). The **eigenvector moment flow generator** $\mathcal{B}(t)$ acting on functions $g : \Omega_n \to \mathbb{R}$ on configurations $\Omega_n = \{\boldsymbol{\eta} \in \mathbb{Z}_{\ge 0}^N : \sum_k \eta_k = n\}$ is

    $$
    (\mathcal{B}(t) g)(\boldsymbol{\eta}) := \sum_{1 \le i \ne j \le N} c_{ij}(t)\, \eta_i (1 + 2\eta_j)\, \bigl(g(\boldsymbol{\eta}^{ij}) - g(\boldsymbol{\eta})\bigr), \qquad c_{ij}(t) := \frac{1}{N(\lambda_i(t) - \lambda_j(t))^2},
    $$

    where $\boldsymbol{\eta}^{ij}$ moves one particle from site $i$ to site $j$ whenever $\eta_i \ge 1$, and terms with $\eta_i = 0$ vanish by the prefactor $\eta_i$ (for $\beta = 2$, the combinatorial factor $\eta_i(1 + 2\eta_j)$ is replaced by $\eta_i(1 + \eta_j)$).

    For $\beta = 1$ the source prints the factor $2\eta_i(1 + 2\eta_j)$ with the same $c_{ij}$ (equation (3.7)), which is twice the rate that follows from the equation for $d\mathbf{u}_k$ above. For one particle at site $i$, Itô's formula gives $\partial_t \mathbb{E}[z_i^2 \mid \boldsymbol{\lambda}] = \sum_{j \ne i} c_{ij}(t)\, \mathbb{E}[z_j^2 - z_i^2 \mid \boldsymbol{\lambda}]$, which is the generator above with $\eta_i = 1$ and $\eta_j = 0$.

## Depends on

- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)

## Proof depends on

- [Dyson Brownian motion stochastic differential equation](../spectral-laws-and-dyson-bm/dyson-brownian-motion-sde.md)
- [Strong well-posedness and non-collision of Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-non-collision-and-matrix-brownian-motion.md)
- [Eigenvalues of matrix Brownian motion follow Dyson Brownian motion](../spectral-laws-and-dyson-bm/dyson-brownian-motion-of-matrix-eigenvalues.md)
- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 2, Definition 2.2 and Section 3, equations (3.3)–(3.5).
- P. Bourgade, H.-T. Yau, and J. Yin, *Random band matrices in the delocalized phase I: Quantum unique ergodicity and universality*, Comm. Pure Appl. Math. 73 (2020), no. 7, 1526–1596, [DOI](https://doi.org/10.1002/cpa.21895), Section 2.
