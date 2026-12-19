# Fixed-energy bulk universality

Fix a symmetry class $\beta\in\{1,2\}$. For each $N\ge 2$, let $H_N$ be an $N\times N$ real symmetric ($\beta=1$) or complex Hermitian ($\beta=2$) random matrix, and let $\mu_N$ be the probability law of its ordered eigenvalues $u_1\le\cdots\le u_N$ on the Weyl chamber. Let $\widetilde\mu_N$ be the symmetrization of $\mu_N$ over all $N!$ permutations. The probability-normalized $k$-point eigenvalue correlation measure $p_N^{(k)}$ is the $k$-coordinate marginal

$$
p_N^{(k)}(du_1\cdots du_k)
:=\int_{\mathbb{R}^{N-k}}\widetilde\mu_N(du_1\cdots du_N).
$$

Write

$$
\rho_{\mathrm{sc}}(E)=\frac{1}{2\pi}\sqrt{(4-E^2)_+}
$$

for the semicircle density, and let $\rho_{k,\beta}$ be the [microscopic bulk correlation limit of the GOE or GUE](goe-gue-microscopic-bulk-correlation-limits.md) in symmetry class $\beta$.

The sequence $(H_N)_{N\ge2}$ has **fixed-energy bulk universality** if, for every integer $k\ge1$, every $\kappa\in(0,2)$, and every continuous compactly supported $O:\mathbb R^k\to\mathbb R$,

$$
\lim_{N\to\infty}\sup_{E\in[-2+\kappa,2-\kappa]}
\left|
N^k\int_{\mathbb R^k}
O\!\left(N\rho_{\mathrm{sc}}(E)(u_1-E,\ldots,u_k-E)\right)
p_N^{(k)}(d\boldsymbol u)
-
\int_{\mathbb R^k}O(\boldsymbol\alpha)\rho_{k,\beta}(\boldsymbol\alpha)\,d\boldsymbol\alpha
\right|=0.
$$

## Depends on

- [Semicircle density](../semicircle-pdfreal.md)
- [GOE and GUE microscopic bulk correlation limits](goe-gue-microscopic-bulk-correlation-limits.md)

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624); exact locators in [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3), Section 2.1, equations (2.2)–(2.3), and the unnumbered display “Fixed energy universality (in the bulk).”
