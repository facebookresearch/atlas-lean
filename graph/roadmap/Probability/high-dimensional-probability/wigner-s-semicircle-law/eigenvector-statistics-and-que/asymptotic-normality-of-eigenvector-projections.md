# Asymptotic normality of eigenvector projections for generalized Wigner matrices

For a generalized Wigner matrix, the projections $\sqrt{N}\,|\langle \mathbf{q}, \mathbf{u}_k\rangle|$ of finitely many eigenvectors onto a fixed unit vector $\mathbf{q}$ have, in the limit, the moments of independent standard real Gaussians, and of standard complex Gaussians in the Hermitian case, uniformly over $\mathbf{q}$ and over index sets in $\mathbb{T}_N$.

Let $(H_N)_{N \ge 2}$ be a sequence of generalized Wigner matrices of symmetry class $\beta \in \{1, 2\}$ in the sense of [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md) (doubly stochastic variance profile $c_1 N^{-1} \le s_{ij} \le C_1 N^{-1}$, moments of $\sqrt{N} h_{ij}$ of every order bounded uniformly in $i, j, N$, and, for $\beta = 2$, the non-degeneracy $\mathbb{E}[\mathbf{h}_{ij}^{*}\mathbf{h}_{ij}] \ge cN^{-1}$ as $2 \times 2$ positive matrices for $\mathbf{h}_{ij} = (\operatorname{Re} h_{ij}, \operatorname{Im} h_{ij})$). Write $\lambda_1 \le \dots \le \lambda_N$ for the eigenvalues and $(\mathbf{u}_1, \dots, \mathbf{u}_N)$ for an orthonormal eigenbasis, $\mathbf{u}_k$ belonging to $\lambda_k$. Let $\mathscr{N}_j, \mathscr{N}^{(1)}_j, \mathscr{N}^{(2)}_j$ be independent standard real Gaussians.

For $\delta > 0$ write

$$
\mathbb{T}_N(\delta) = \llbracket 1, N^{1/4} \rrbracket \cup \llbracket N^{1-\delta}, N - N^{1-\delta} \rrbracket \cup \llbracket N - N^{1/4}, N \rrbracket .
$$

**Theorem (Bourgade–Yau, Theorem 1.2).** There is a $\delta > 0$, depending only on the ensemble, such that, writing $\mathbb{T}_N = \mathbb{T}_N(\delta)$, for every $m \in \mathbb{N}$ and every polynomial $P$ in $m$ variables there is an $\varepsilon = \varepsilon(P) > 0$ with, for all large enough $N$,

$$
\sup_{I \subset \mathbb{T}_N,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(N|\langle \mathbf{q}, \mathbf{u}_k\rangle|^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((|\mathscr{N}_j|^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}
$$

in the symmetric case $\beta = 1$, and

$$
\sup_{I \subset \mathbb{T}_N,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(2N|\langle \mathbf{q}, \mathbf{u}_k\rangle|^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((|\mathscr{N}^{(1)}_j|^2 + |\mathscr{N}^{(2)}_j|^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}
$$

in the Hermitian case $\beta = 2$, the supremum being over deterministic unit vectors $\mathbf{q} \in \mathbb{R}^N$. In particular $\sqrt{N}(|\langle \mathbf{q}, \mathbf{u}_k\rangle|)_{k \in I} \to (|\mathscr{N}_j|)_{j=1}^m$, respectively $\sqrt{2N}(|\langle \mathbf{q}, \mathbf{u}_k\rangle|)_{k \in I} \to (|\mathscr{N}^{(1)}_j + \mathrm{i}\mathscr{N}^{(2)}_j|)_{j=1}^m$, in the sense of convergence of moments.

The index set $\mathbb{T}_N$ is the edge and the bulk; the intermediate regime $\llbracket N^{1/4}, N^{1-\delta} \rrbracket$ and its reflection are left out, which is where the source reports that the [level repulsion estimate](level-repulsion-estimate-for-generalized-wigner-matrices.md) its proof uses had not been worked out.

The source proves it in two steps: the projections of a Gaussian-divisible matrix are already asymptotically Gaussian at a short time, and the Gaussian component is then removed by a four-moment comparison, the initial matrix of the flow being chosen so that its evolution matches the given ensemble to the order that comparison needs.

## Remarks

The source's claims beyond the statement above. Its Section 5, after the definition of the level repulsion estimate, reports: "such level repulsion estimates for generalized Wigner matrices was proved near the edge (more precisely for $0 \le \hat k \le N^{1/4}$) [7, Theorem 2.7] and in the bulk [16] via the universality of gap statistics. In the intermediate regime, the level repulsion in this sense has not been worked out although it is clear that the techniques developed in these papers can be adapted to prove such results." Here [7] is the Bourgade–Erdős–Yau paper and [16] the Erdős–Yau survey, both listed below. It then states: "From now on, we will assume that this level repulsion estimate holds in the region $\mathbb{T}_N = \llbracket 1, N^{1/4}\rrbracket \cup \llbracket N^{1-\delta}, N - N^{1-\delta}\rrbracket \cup \llbracket N - N^{1/4}, N\rrbracket$ needed for Theorem 1.2 and its corollaries." The statement of Theorem 1.2 in Section 1 carries no such hypothesis.

Closing the proof, the source writes: "By the eigenvector comparison theorem, Theorem 5.2, we have proved [the displayed bound] and this concludes our proof of Theorem 1.2." Neither credited work is cited with a locator for the estimate in the form of Definition 5.1, and the comparison theorem is stated under the uniform estimate while the source applies it under the estimate on $\mathbb{T}_N$.

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Asymptotic normality of eigenvector projections for Gaussian-divisible matrices](gaussian-divisible-eigenvector-normality.md)
- [Eigenvector comparison theorem for generalized Wigner matrices](eigenvector-comparison-theorem.md)
- [Level repulsion estimate for generalized Wigner matrices](level-repulsion-estimate-for-generalized-wigner-matrices.md)
- [Four-moment matching for a Gaussian-divisible entry](../dyson-bm-bulk-and-edge-universality/four-moment-matching-for-a-gaussian-divisible-entry.md)
- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in the preprint [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301), whose numbering the locators below use: Section 1, Definition 1.1 and Theorem 1.2, and Section 5 (the standing level repulsion assumption on $\mathbb{T}_N$, quoted above, and the proof of Theorem 1.2).
- A. Knowles and J. Yin, *Eigenvector distribution of Wigner matrices*, Probab. Theory Related Fields 155 (2013), no. 3–4, 543–582, [DOI](https://doi.org/10.1007/s00440-011-0407-y), Theorem 1.10 as the source cites it: an eigenvector comparison theorem for two generalized Wigner ensembles, stated for eigenvector components, which the source extends to projections on a fixed direction.
- P. Bourgade, L. Erdős and H.-T. Yau, *Edge universality of beta ensembles*, Comm. Math. Phys. 332 (2014), no. 1, 261–353, [DOI](https://doi.org/10.1007/s00220-014-2120-z), the work the source credits for the estimate near the edge, cited there as Theorem 2.7, which [Edge universality for beta-ensembles and generalized Wigner matrices](../dyson-bm-bulk-and-edge-universality/edge-dyson-bm-relaxation-and-tracy-widom-universality.md) states as its item 2; the source's bibliography gives the work the title *Edge universality for generalized Wigner matrices* at the same volume and pages.
- L. Erdős and H.-T. Yau, *Universality of local spectral statistics of random matrices*, Bull. Amer. Math. Soc. (N.S.) 49 (2012), no. 3, 377–414, [DOI](https://doi.org/10.1090/S0273-0979-2012-01372-1), the work the source credits for the estimate in the bulk, through the universality of gap statistics; it is a survey.
