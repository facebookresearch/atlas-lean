# Asymptotic normality of eigenvector projections for Gaussian-divisible matrices

Along the matrix Ornstein–Uhlenbeck flow started from any generalized Wigner matrix, the eigenvector projections already have, in the limit, the moments of independent standard real Gaussians at time $t = N^{-1/4+\delta}$, at every index in the spectrum, with error $C N^{\varepsilon - 2\delta}$.

Let $(H_0)$ run over a sequence of symmetric generalized Wigner matrices, $H_0$ of size $N$, with constants uniform in $N$, and let $(H_t)_{t \ge 0}$ solve the symmetric matrix Dyson Brownian motion of [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md), so that $H_t$ has the law of $e^{-t/2}H_0 + (1 - e^{-t})^{1/2}U$ with $U$ an independent GOE matrix. Let $(\mathbf{u}_1(t), \dots, \mathbf{u}_N(t))$ be an orthonormal eigenbasis of $H_t$, and let $\mathscr{N}_1, \dots, \mathscr{N}_m$ be independent standard real Gaussians.

**Corollary (Bourgade–Yau, Corollary 4.4).** Let $\delta > 0$ be arbitrarily small and $t = N^{-1/4+\delta}$. For every $m \in \mathbb{N}$, every polynomial $P$ in $m$ variables and every $\varepsilon > 0$ there is a constant $C$ such that, for all large enough $N$,

$$
\sup_{I \subset \llbracket 1, N \rrbracket,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(N\langle \mathbf{q}, \mathbf{u}_k(t)\rangle^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((\mathscr{N}_j^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le C N^{\varepsilon - 2\delta}.
$$

**The Hermitian case.** The source carries out the whole of this section for the symmetric ensemble, noting that "the Hermitian case can be treated with the same arguments and only notational changes". In that case $H_0$ is a Hermitian generalized Wigner matrix, the added matrix is GUE, and the conclusion reads

$$
\sup_{I \subset \llbracket 1, N \rrbracket,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(2N|\langle \mathbf{q}, \mathbf{u}_k(t)\rangle|^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((|\mathscr{N}^{(1)}_j|^2 + |\mathscr{N}^{(2)}_j|^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le C N^{\varepsilon - 2\delta},
$$

with $\mathscr{N}^{(1)}_j, \mathscr{N}^{(2)}_j$ independent standard real Gaussians, the scale $2N$ and the limit being those of the complex case throughout the source.

The source states this for the additive flow $H_0 + \sqrt{t}\,U$; since $e^{-t/2}H_0 + (1 - e^{-t})^{1/2}U = e^{-t/2}(H_0 + \sqrt{e^t - 1}\,U)$ has the same eigenvectors and $e^t - 1 = t(1 + O(t))$, the form above follows by rescaling, as the source notes in its proof of Theorem 1.2.

Unlike the statement for a general generalized Wigner matrix, the index set $I$ here ranges over the whole spectrum $\llbracket 1, N\rrbracket$, not only over $\mathbb{T}_N$: the restriction to $\mathbb{T}_N$ enters only when the Gaussian component is removed. The proof is the relaxation of the eigenvector moment flow: the observables of that flow are exactly the moments $\mathbb{E}[\prod_k \langle \mathbf{q}, \mathbf{u}_k(t)\rangle^{2\eta_k} \mid H_0, \boldsymbol{\lambda}]$, over configurations of nonnegative integers $\eta_k$ with finitely many nonzero, conditional on the initial matrix and the eigenvalue path, divided by their Gaussian values, so the maximum-principle relaxation bound of the flow, together with the isotropic local semicircle law, which holds for all times with an arbitrarily small error exponent, gives the displayed estimate.

## Depends on

- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Maximum principle and finite-speed relaxation of the eigenvector moment flow](emf-maximum-principle-and-finite-speed-propagation.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](isotropic-eigenvector-delocalization.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in the preprint [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301), whose numbering the locators below use: Section 4, Theorem 4.3 and Corollary 4.4 with its proof, the sentence opening Section 4 on the Hermitian case, and Section 5, the proof of Theorem 1.2, where the corollary's additive flow $H_0 + \sqrt{t}\,U$ is carried "by simple rescaling" to the Ornstein–Uhlenbeck form used here.
