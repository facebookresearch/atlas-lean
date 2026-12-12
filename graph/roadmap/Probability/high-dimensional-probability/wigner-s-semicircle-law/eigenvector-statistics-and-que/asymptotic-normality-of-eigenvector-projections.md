# Asymptotic normality of eigenvector projections for generalized Wigner matrices

For a generalized Wigner matrix, the projections $\sqrt{N}\,|\langle \mathbf{q}, \mathbf{u}_k\rangle|$ of finitely many eigenvectors onto a fixed unit vector $\mathbf{q}$ have, in the limit, the moments of independent standard Gaussians, uniformly over $\mathbf{q}$ and over index sets in $\mathbb{T}_N$.

Let $(H_N)_{N \ge 2}$ be a sequence of generalized Wigner matrices of symmetry class $\beta \in \{1, 2\}$ in the sense of [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md) (doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$, moments of $\sqrt{N} h_{ij}$ of every order bounded uniformly in $i, j, N$, and, for $\beta = 2$, the non-degeneracy $\mathbb{E}[\mathbf{h}_{ij}^{*}\mathbf{h}_{ij}] \ge cN^{-1}$ as $2 \times 2$ positive matrices for $\mathbf{h}_{ij} = (\operatorname{Re} h_{ij}, \operatorname{Im} h_{ij})$). Write $\lambda_1 \le \dots \le \lambda_N$ for the eigenvalues and $(\mathbf{u}_1, \dots, \mathbf{u}_N)$ for an orthonormal eigenbasis, $\mathbf{u}_k$ belonging to $\lambda_k$. Let $\mathscr{N}_j, \mathscr{N}^{(1)}_j, \mathscr{N}^{(2)}_j$ be independent standard real Gaussians.

For $\delta > 0$ write

$$
\mathbb{T}_N(\delta) = \llbracket 1, N^{1/4} \rrbracket \cup \llbracket N^{1-\delta}, N - N^{1-\delta} \rrbracket \cup \llbracket N - N^{1/4}, N \rrbracket .
$$

**Theorem (Bourgade–Yau, Theorem 1.2).** There is a $\delta > 0$, depending only on the ensemble, with the following property. Write $\mathbb{T}_N = \mathbb{T}_N(\delta)$ and assume that the ensemble satisfies the [level repulsion estimate](level-repulsion-estimate-for-generalized-wigner-matrices.md) at every energy $E$ with $\gamma_k \le E \le \gamma_{k+1}$ for some $k \in \mathbb{T}_N$. Then for every $m \in \mathbb{N}$ and every polynomial $P$ in $m$ variables there is an $\varepsilon = \varepsilon(P) > 0$ with, for all large enough $N$,

$$
\sup_{I \subset \mathbb{T}_N,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(N|\langle \mathbf{q}, \mathbf{u}_k\rangle|^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((|\mathscr{N}_j|^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}
$$

in the symmetric case $\beta = 1$, and

$$
\sup_{I \subset \mathbb{T}_N,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(2N|\langle \mathbf{q}, \mathbf{u}_k\rangle|^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((|\mathscr{N}^{(1)}_j|^2 + |\mathscr{N}^{(2)}_j|^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}
$$

in the Hermitian case $\beta = 2$, the supremum being over deterministic unit vectors $\mathbf{q} \in \mathbb{R}^N$. In particular $\sqrt{N}(|\langle \mathbf{q}, \mathbf{u}_k\rangle|)_{k \in I} \to (|\mathscr{N}_j|)_{j=1}^m$, respectively $\sqrt{2N}(|\langle \mathbf{q}, \mathbf{u}_k\rangle|)_{k \in I} \to (|\mathscr{N}^{(1)}_j + \mathrm{i}\mathscr{N}^{(2)}_j|)_{j=1}^m$, in the sense of convergence of moments.

The index set $\mathbb{T}_N$ is the edge and the bulk: the intermediate regime $\llbracket N^{1/4}, N^{1-\delta} \rrbracket$ and its reflection are left out because that is where the level repulsion estimate the proof needs was not available. The hypothesis is the localized one the eigenvector comparison theorem is applied under, level repulsion at the energies of the compared indices only, not at every energy of the spectrum. The source states the theorem under the standing assumption that this estimate holds on $\mathbb{T}_N$, reporting that it was proved near the edge, for $\min(k, N+1-k) \le N^{1/4}$, by Bourgade, Erdős and Yau, and in the bulk by Erdős and Yau through the universality of gap statistics.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [Classical semicircle eigenvalue quantiles](../local-laws-and-rigidity/classical-semicircle-eigenvalue-quantiles.md)
- [Level repulsion estimate for generalized Wigner matrices](level-repulsion-estimate-for-generalized-wigner-matrices.md)
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Asymptotic normality of eigenvector projections for Gaussian-divisible matrices](gaussian-divisible-eigenvector-normality.md)
- [Eigenvector comparison theorem for generalized Wigner matrices](eigenvector-comparison-theorem.md)
- [Four-moment matching for a Gaussian-divisible entry](../dyson-bm-bulk-and-edge-universality/four-moment-matching-for-a-gaussian-divisible-entry.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 1, Definition 1.1 and Theorem 1.2, and Section 5 (the standing level repulsion assumption on $\mathbb{T}_N$ and the proof of Theorem 1.2).
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, Probab. Theory Related Fields 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y), Theorem 1.10, which gives the same conclusion for ensembles whose first four moments match those of a Gaussian-divisible one.
- P. Bourgade, L. Erdős and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), the paper Bourgade–Yau credit for the level repulsion estimate near the edge.
- L. Erdős and H.-T. Yau, *Universality of local spectral statistics of random matrices*, Bull. Amer. Math. Soc. (N.S.) 49 (2012), no. 3, 377–414, [DOI](https://doi.org/10.1090/S0273-0979-2012-01372-1) (gap universality, from which the bulk level repulsion estimate follows).
