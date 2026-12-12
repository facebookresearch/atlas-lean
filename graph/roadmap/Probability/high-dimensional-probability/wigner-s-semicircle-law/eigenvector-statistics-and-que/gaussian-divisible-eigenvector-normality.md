# Asymptotic normality of eigenvector projections for Gaussian-divisible matrices

Along the matrix Ornstein–Uhlenbeck flow started from any generalized Wigner matrix, the eigenvector projections are already asymptotically Gaussian at time $t = N^{-1/4+\delta}$, at every index in the spectrum, with error $C N^{\varepsilon - 2\delta}$.

Fix $N \ge 2$ and a deterministic unit vector $\mathbf{q} \in \mathbb{R}^N$. Let $H_0$ be a symmetric generalized Wigner matrix and let $(H_t)_{t \ge 0}$ solve the symmetric matrix Dyson Brownian motion of [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md), so that $H_t$ has the law of $e^{-t/2}H_0 + (1 - e^{-t})^{1/2}U$ with $U$ an independent GOE matrix. Let $(\mathbf{u}_1(t), \dots, \mathbf{u}_N(t))$ be an orthonormal eigenbasis of $H_t$, and let $\mathscr{N}_1, \dots, \mathscr{N}_m$ be independent standard real Gaussians.

**Corollary (Bourgade–Yau, Corollary 4.4).** Let $\delta > 0$ be arbitrarily small and $t = N^{-1/4+\delta}$. For every $m \in \mathbb{N}$, every polynomial $P$ in $m$ variables and every $\varepsilon > 0$ there is a constant $C$ such that, for all large enough $N$,

$$
\sup_{I \subset \llbracket 1, N \rrbracket,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(N\langle \mathbf{q}, \mathbf{u}_k(t)\rangle^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((\mathscr{N}_j^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le C N^{\varepsilon - 2\delta}.
$$

**The Hermitian case.** The source carries out the whole of this section for the symmetric ensemble, noting that "the Hermitian case can be treated with the same arguments and only notational changes". In that case $H_0$ is a Hermitian generalized Wigner matrix, the added matrix is GUE, and the conclusion reads

$$
\sup_{I \subset \llbracket 1, N \rrbracket,\, |I| = m,\, |\mathbf{q}| = 1} \Bigl|\mathbb{E}\Bigl[P\bigl(\bigl(2N|\langle \mathbf{q}, \mathbf{u}_k(t)\rangle|^2\bigr)_{k \in I}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((|\mathscr{N}^{(1)}_j|^2 + |\mathscr{N}^{(2)}_j|^2)_{j=1}^m\bigr)\Bigr]\Bigr| \le C N^{\varepsilon - 2\delta},
$$

with $\mathscr{N}^{(1)}_j, \mathscr{N}^{(2)}_j$ independent standard real Gaussians, the scale $2N$ and the limit being those of the complex case throughout the source.

**An optimal-time route in the bulk.** The same conclusion, with an error $N^{-c}$, holds at the much shorter time $t = N^{-1+\varepsilon}$ when the index set is restricted to the bulk $\llbracket \alpha N, (1-\alpha)N\rrbracket$ for a fixed $\alpha > 0$, and when the initial matrix satisfies the isotropic local law estimate conditionally. That route rests on the finite-speed-of-propagation half of the relaxation estimate rather than on the global maximum principle; the proof of the theorem for a general generalized Wigner matrix does not need it, and uses the time $t = N^{-1/4+\delta}$ above.

Unlike the statement for a general generalized Wigner matrix, the index set $I$ here ranges over the whole spectrum $\llbracket 1, N\rrbracket$, not only over $\mathbb{T}_N$: the restriction to $\mathbb{T}_N$ enters only when the Gaussian component is removed. The proof is the relaxation of the eigenvector moment flow: the observables $f_t(\boldsymbol{\eta})$ of the flow are exactly the moments $\mathbb{E}[\prod_k \langle \mathbf{q}, \mathbf{u}_k(t)\rangle^{2\eta_k} \mid H_0, \boldsymbol{\lambda}]$, conditional on the initial matrix and the eigenvalue path, divided by their Gaussian values, so the bound $|f_t(\boldsymbol{\eta}) - 1| \le C N^{n\omega + \varepsilon - 2\delta}$ of the maximum principle, together with the isotropic local semicircle law, which holds for all times with $\xi$ arbitrarily small and lets $\omega = 2\xi$ be taken arbitrarily small, gives the displayed estimate.

## Depends on

- [Gaussian-divisible Wigner matrices and matrix Ornstein–Uhlenbeck flow](../dyson-bm-bulk-and-edge-universality/gaussian-divisible-matrix-and-ou-flow.md)
- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)
- [The multivariate Gaussian density](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Proof depends on

- [Maximum principle and finite-speed relaxation of the eigenvector moment flow](emf-maximum-principle-and-finite-speed-propagation.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](isotropic-eigenvector-delocalization.md)
- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 4, Theorem 4.3 and Corollary 4.4 with its proof, the sentence opening Section 4 on the Hermitian case, and Section 7, Theorem 7.1, for the bulk route at $t = N^{-1+\varepsilon}$.
