# GOE and GUE microscopic bulk correlation limits

Fix $\beta\in\{1,2\}$, with $\beta=1$ for the GOE and $\beta=2$ for the GUE, in the normalization whose limiting density is the semicircle law on $[-2,2]$. Let $p_{N,\beta}^{(k)}$ be the $k$-point eigenvalue correlation function. For every fixed integer $k\ge1$, there is a locally bounded function $\rho_{k,\beta}:\mathbb R^k\to[0,\infty)$ such that

$$
\frac{p_{N,\beta}^{(k)}\!\left(E+\frac{v_1}{N\rho_{\mathrm{sc}}(E)},\ldots,E+\frac{v_k}{N\rho_{\mathrm{sc}}(E)}\right)}{\rho_{\mathrm{sc}}(E)^k}
=\rho_{k,\beta}(\boldsymbol v)+O(N^{-1/2})
$$

uniformly for $(\boldsymbol v,E)$ in every compact subset of $\mathbb R^k\times(-2,2)$. In particular, the microscopic limit exists and is independent of the bulk energy $E$.

## Depends on

- [Semicircle density](../semicircle-pdfreal.md)
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md)

## Proof depends on

- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Expansion

The GOE Pfaffian-kernel asymptotics and the uniform $O(N^{-1/2})$ estimates at arbitrary bulk energy still need their own proof pages. The cited source credits its GOE estimate to Shcherbina, Theorem 3, and Deift–Gioev; the existing Gaudin–Mehta page covers only the GUE kernel at the origin.

## Sources

- P. Bourgade, L. Erdős, H.-T. Yau, and J. Yin, *Fixed energy universality for generalized Wigner matrices*, *Comm. Pure Appl. Math.* 69 (2016), no. 10, 1815–1881, [DOI](https://doi.org/10.1002/cpa.21624), Section 2.1, equation (2.3), and Section 4, Lemma 4.3 and equation (4.11). The relations were checked against the TeX source of [arXiv:1407.5606v3](https://arxiv.org/abs/1407.5606v3), and the wording and numbering were checked in the authors' manuscript dated 2015-09-14, which matches the published text.
