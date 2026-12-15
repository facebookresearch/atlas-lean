# Probabilistic quantum unique ergodicity and eigenstate thermalization for Wigner matrices

Each eigenvector $\mathbf{u}_k$ ($k \in \mathbb{T}_N$) of a generalized Wigner matrix satisfies $\frac{N}{|a_N|}\langle \mathbf{u}_k, a_N \mathbf{u}_k\rangle \to 0$ in probability for zero-sum $a_N$ ($|a_N| \to \infty$), and i.i.d. Wigner eigenvectors satisfy $|\langle \mathbf{u}_k, A \mathbf{u}_l \rangle| \prec N^{-1/2}\|A\|$ globally and $\prec N^{-1/2}\langle |A|^2 \rangle^{1/2}$ in the bulk for traceless $A$.

Let $H$ be an $N \times N$ real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) random matrix ($N \ge 2$) with orthonormal eigenbasis $(\mathbf{u}_1, \dots, \mathbf{u}_N)$.

1. **Probabilistic local Quantum Unique Ergodicity (QUE) (Bourgade–Yau, Corollary 1.4):** Let $H$ be a generalized Wigner matrix satisfying Bourgade–Yau Definition 1.1. Then there exists $\varepsilon > 0$ such that for any $\delta > 0$ there exists $C > 0$ such that, for any deterministic $a_N : \llbracket 1, N \rrbracket \to [-1, 1]$ with $\sum_{\alpha=1}^N a_N(\alpha) = 0$ and nonempty support, and any $k \in \mathbb{T}_N$ (the index set of Bourgade–Yau, Theorem 1.2), writing $|a_N| := |\{\alpha : a_N(\alpha) \ne 0\}|$ and $\langle \mathbf{u}_k, a_N \mathbf{u}_k \rangle := \sum_{\alpha=1}^N |u_k(\alpha)|^2 a_N(\alpha)$,

    $$
    \mathbb{P}\!\left(\left|\frac{N}{|a_N|} \langle \mathbf{u}_k, a_N \mathbf{u}_k \rangle\right| > \delta\right) \le C\bigl(N^{-\varepsilon} + |a_N|^{-1}\bigr).
    $$

2. **Eigenstate Thermalization Hypothesis (ETH) for Wigner matrices:** Let $H$ be a Wigner matrix satisfying Cipolloni–Erdős–Schröder (2021), Assumption 1 (arXiv Assumption 2.1): entries are independent and identically distributed up to Hermitian symmetry, $w_{ab} \stackrel{d}{=} N^{-1/2} \chi_{\mathrm{od}}$ for $a < b$ and $w_{aa} \stackrel{d}{=} N^{-1/2} \chi_{\mathrm{d}}$, with $\mathbb{E}\chi_{\mathrm{od}} = \mathbb{E}\chi_{\mathrm{d}} = 0$, $\mathbb{E}|\chi_{\mathrm{od}}|^2 = 1$, $\mathbb{E}\chi_{\mathrm{od}}^2 \in \mathbb{R}$ in the complex case, and all moments finite ($\mathbb{E}|\chi_{\mathrm{d}}|^p + \mathbb{E}|\chi_{\mathrm{od}}|^p \le C_p$ for all $p \in \mathbb{N}$). For any deterministic $N \times N$ matrix $A$ with $\operatorname{tr} A = 0$, writing $\|A\|$ for the operator norm and $\langle |A|^2 \rangle := N^{-1} \operatorname{tr}(A^* A)$, one has uniformly over the entire spectrum $1 \le k, l \le N$ (Cipolloni–Erdős–Schröder 2021, Theorem 1; arXiv Theorem 2.2),

    $$
    \bigl|\langle \mathbf{u}_k, A \mathbf{u}_l \rangle\bigr| \prec \frac{\|A\|}{\sqrt{N}}.
    $$

    Under Cipolloni–Erdős–Schröder (2022), Assumption 1 (arXiv Assumption 2.1; additionally $\mathbb{E}\chi_{\mathrm{od}}^2 = 0$, $\mathbb{E}\chi_{\mathrm{d}}^2 = 1$ in the complex case and $\mathbb{E}\chi_{\mathrm{d}}^2 = 2$ in the real case), for any fixed bulk margin $\delta \in (0, 1/2)$ one has uniformly over bulk indices $k, l \in [\delta N, (1 - \delta) N]$ (Cipolloni–Erdős–Schröder 2022, Theorem 2.6) the rank-uniform sharpening

    $$
    \bigl|\langle \mathbf{u}_k, A \mathbf{u}_l \rangle\bigr| \prec \frac{\langle |A|^2 \rangle^{1/2}}{\sqrt{N}}.
    $$

## Depends on

- [Generalized Wigner matrices and stochastic domination](../local-laws-and-rigidity/generalized-wigner-matrix-and-stochastic-domination.md)

## Proof depends on

- [Isotropic local semicircle law](../local-laws-and-rigidity/isotropic-local-semicircle-law.md)
- [Isotropic eigenvector delocalization for generalized Wigner matrices](isotropic-eigenvector-delocalization.md)
- [Global relaxation of the eigenvector moment flow by the maximum principle](emf-relaxation/global-relaxation-maximum-principle.md)
- [Bulk relaxation of the eigenvector moment flow at the optimal time](emf-relaxation/bulk-relaxation-at-optimal-time.md)
- [The resolvent control events are overwhelmingly likely](emf-relaxation/resolvent-control-events-are-likely.md)
- [Finite speed of propagation holds uniformly with overwhelming probability](emf-relaxation/uniform-finite-speed-of-propagation.md)
- [Asymptotic Gaussianity of eigenvector entries of generalized Wigner matrices](asymptotic-gaussianity-of-wigner-eigenvectors-statement.md)

## Expansion

Decompose probabilistic QUE and ETH into three modular components following Bourgade–Yau (2017) and Cipolloni–Erdős–Schröder (2021, 2022):

1. **Second-moment QUE via two-coordinate eigenvector asymptotic independence:** evaluate $\mathbb{E}\bigl[\bigl(\sum_{\alpha=1}^N a_N(\alpha) N |u_k(\alpha)|^2\bigr)^2\bigr]$ using the $n = 2$ eigenvector moment flow and isotropic comparison to prove $\operatorname{Cov}(N|u_k(\alpha)|^2, N|u_k(\beta)|^2) = O(N^{-\varepsilon})$ for $\alpha \ne \beta$ and $k \in \mathbb{T}_N$.
2. **Multi-resolvent local law for traceless observables:** prove the global two-resolvent bound with $\|A\|^2$ across the spectrum, and in the bulk ($|\operatorname{Re} z_1|, |\operatorname{Re} z_2| \le 2 - \delta'$) the rank-uniform bound $\langle \operatorname{Im} G(z_1)\, A\, \operatorname{Im} G(z_2)\, A^* \rangle \prec \langle |A|^2 \rangle$ for $\operatorname{tr} A = 0$ down to $\eta_1, \eta_2 \ge N^{-1+\varepsilon}$ via cumulant expansion and self-consistent multi-resolvent equations.
3. **Extraction of eigenvector overlaps:** bound $|\langle \mathbf{u}_k, A \mathbf{u}_l \rangle|^2 \le N \eta^2 \langle \operatorname{Im} G(\lambda_k + i\eta)\, A\, \operatorname{Im} G(\lambda_l + i\eta)\, A^* \rangle$ at $\eta = N^{-1+\varepsilon}$ to deduce the global $N^{-1/2} \|A\|$ ETH bound for all $k, l$ and the rank-uniform $N^{-1/2} \langle |A|^2 \rangle^{1/2}$ bound in the bulk.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, Comm. Math. Phys. 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6), Section 1, Corollary 1.4.
- G. Cipolloni, L. Erdős, and D. Schröder, *Eigenstate thermalization hypothesis for Wigner matrices*, Comm. Math. Phys. 388 (2021), no. 2, 1005–1048, [DOI](https://doi.org/10.1007/s00220-021-04239-z), Assumption 1 and Theorem 1 (arXiv Section 2, Assumption 2.1 and Theorem 2.2; operator norm bound).
- G. Cipolloni, L. Erdős, and D. Schröder, *Rank-uniform local law for Wigner matrices*, Forum Math. Sigma 10 (2022), e96, [DOI](https://doi.org/10.1017/fms.2022.86), Assumption 1 (arXiv Section 2, Assumption 2.1) and Theorem 2.6 (bulk normalized Hilbert–Schmidt ETH bound).
