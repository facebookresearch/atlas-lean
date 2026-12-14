# Asymptotic normality of eigenvector entries of generalized Wigner matrices

Taking the fixed direction to be a coordinate vector, the entries $\sqrt{N}\,u_k(\alpha)$ of a single eigenvector of a generalized Wigner matrix, over finitely many coordinates $\alpha$, have in the limit the moments of independent standard real Gaussians, and of standard complex Gaussians in the Hermitian case, once the eigenvector's arbitrary phase is averaged out.

Let $(H_N)_{N \ge 2}$ be a sequence of generalized Wigner matrices of symmetry class $\beta \in \{1, 2\}$, with eigenvalues $\lambda_1 \le \dots \le \lambda_N$, an orthonormal eigenbasis $(\mathbf{u}_1, \dots, \mathbf{u}_N)$, and $\mathbb{T}_N = \llbracket 1, N^{1/4} \rrbracket \cup \llbracket N^{1-\delta}, N - N^{1-\delta}\rrbracket \cup \llbracket N - N^{1/4}, N\rrbracket$ for the $\delta$ given by [Asymptotic normality of eigenvector projections for generalized Wigner matrices](asymptotic-normality-of-eigenvector-projections.md). Eigenvectors are defined only up to a phase, so let $\omega$ be independent of $H_N$ and uniform on $\{0, \pi\}$ for $\beta = 1$, uniform on $(0, 2\pi)$ for $\beta = 2$; write $u_k(\alpha)$ for the $\alpha$-th entry of $\mathbf{u}_k$, and let $\mathscr{N}_j, \mathscr{N}^{(1)}_j, \mathscr{N}^{(2)}_j$ be independent standard real Gaussians.

**Corollary (Bourgade–Yau, Corollary 1.3).** Fix $\ell \in \mathbb{N}$. For every polynomial $P$ in $\ell$ variables there is an $\varepsilon = \varepsilon(P) > 0$ such that, for all large enough $N$,

$$
\sup_{J \subset \llbracket 1, N \rrbracket,\, |J| = \ell,\, k \in \mathbb{T}_N} \Bigl|\mathbb{E}\Bigl[P\bigl(\sqrt{N}\,(e^{\mathrm{i}\omega} u_k(\alpha))_{\alpha \in J}\bigr)\Bigr] - \mathbb{E}\Bigl[P\bigl((\mathscr{N}_j)_{j=1}^{\ell}\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}
$$

for the real ensemble, and for every polynomial $Q$ in $2\ell$ variables there is an $\varepsilon = \varepsilon(Q) > 0$ with

$$
\sup_{J \subset \llbracket 1, N \rrbracket,\, |J| = \ell,\, k \in \mathbb{T}_N} \Bigl|\mathbb{E}\Bigl[Q\bigl(\sqrt{2N}\,(e^{\mathrm{i}\omega} u_k(\alpha), e^{-\mathrm{i}\omega}\overline{u_k(\alpha)})_{\alpha \in J}\bigr)\Bigr] - \mathbb{E}\Bigl[Q\bigl((\mathscr{N}^{(1)}_j + \mathrm{i}\mathscr{N}^{(2)}_j, \mathscr{N}^{(1)}_j - \mathrm{i}\mathscr{N}^{(2)}_j)_{j=1}^{\ell}\bigr)\Bigr]\Bigr| \le N^{-\varepsilon}
$$

for the complex ensemble. So $\sqrt{N}(u_k(\alpha))_{\alpha \in J} \to (\mathscr{N}_j)_{j=1}^{\ell}$, respectively $\sqrt{2N}(u_k(\alpha))_{\alpha \in J} \to (\mathscr{N}^{(1)}_j + \mathrm{i}\mathscr{N}^{(2)}_j)_{j=1}^{\ell}$, in the sense of convergence of moments modulo the phase.

The phase is what makes the statement well posed, not a technical device: without it the moments are not determined, since $\mathbf{u}_k$ and $-\mathbf{u}_k$ are both eigenvectors in the real case, and $\lambda \mathbf{u}_k$ with $|\lambda| = 1$ in the complex one. A monomial that is not invariant under the phase has both sides zero.

In the real case the passage from the projection theorem, which controls only the quantities $N|\langle \mathbf{q}, \mathbf{u}_k\rangle|^2$, to arbitrary joint moments of the entries is the source's Vandermonde argument: the projection bound holds for every real unit $\mathbf{q}$ supported in $J$, so the coefficients of the resulting polynomial in $(q_\alpha)_{\alpha \in J}$, which are the joint moments, are each $O(N^{-\varepsilon})$. That argument does not reach the complex case from the projection theorem as stated, whose vectors $\mathbf{q}$ are real: with a real $\mathbf{q}$ the law of $|\langle \mathbf{q}, \mathbf{u}_k\rangle|^2$ is unchanged by conjugating $\mathbf{u}_k$, so a phase-invariant moment such as $\mathbb{E}[(u_k(\alpha_1)\overline{u_k(\alpha_2)})^2]$, which the second display controls, is not separated from $\mathbb{E}[|u_k(\alpha_1)|^2|u_k(\alpha_2)|^2]$ by these coefficients. The source states the corollary for both symmetry classes and writes out the argument for the symmetric one.

## Depends on

- [Asymptotic normality of eigenvector projections for generalized Wigner matrices](asymptotic-normality-of-eigenvector-projections.md)
- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Asymptotic normality of eigenvector projections for generalized Wigner matrices](asymptotic-normality-of-eigenvector-projections.md)

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in the preprint [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301), whose numbering the locators below use: Section 1, Corollary 1.3, with its proof in Section 5.
