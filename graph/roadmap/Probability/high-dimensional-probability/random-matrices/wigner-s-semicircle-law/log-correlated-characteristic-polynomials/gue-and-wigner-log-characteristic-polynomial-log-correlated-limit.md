# Hermitian Wigner and beta-ensemble log-characteristic polynomials as log-correlated fields

For a Wigner matrix ($\beta \in \{1, 2\}$) or one-cut regular $\beta$-ensemble ($\beta > 0$), the centered log-characteristic polynomial exhibits variance $\frac{1}{\beta}\log N$ at every bulk energy and has limiting finite-dimensional and test-function covariances given by the logarithmic kernel $\frac{1}{\beta}\log|E_1 - E_2|^{-1}$ plus smooth cumulant terms.

Let $H_N$ be an $N \times N$ real symmetric ($\beta = 1$) or complex Hermitian ($\beta = 2$) Wigner matrix with subexponential tails, off-diagonal variance $N^{-1}$, normalized diagonal variance $w_2 := N \mathbb{E}[H_{ii}^2]$, and fourth cumulant $\kappa_4 := \mathbb{E}[|\sqrt{N}\, H_{ij}|^4] - (1 + 2/\beta)$ for $i \ne j$ (with $\operatorname{Re} H_{ij}$ and $\operatorname{Im} H_{ij}$ independent of equal variance for $\beta = 2$). Let $L_N(E) := \sum_{j=1}^N \log(E - \lambda_j) - N \int_{-2}^2 \log(E - x) \rho_{\mathrm{sc}}(x)\, dx$ be its centered log-characteristic polynomial (for a general one-cut regular $\beta$-ensemble with equilibrium measure $\mu_V$ supported on $[a, b]$, replace $\rho_{\mathrm{sc}}(x)\,dx$ by $d\mu_V(x)$). Fix a compact bulk interval $I \subset (-2, 2)$ (or $I \subset (a, b)$).

1. **Pointwise log-Gaussian central limit theorem:** For every fixed bulk energy $E \in (-2, 2)$ (or $E \in (a, b)$ for a general one-cut regular $\beta$-ensemble), as $N \to \infty$,

    $$
    \frac{\operatorname{Re} L_N(E) - \mathbb{E}[\operatorname{Re} L_N(E)]}{\sqrt{\frac{1}{\beta}\log N}} \xrightarrow{d} \mathcal{N}(0, 1), \qquad \frac{\operatorname{Im} L_N(E)}{\sqrt{\frac{1}{\beta}\log N}} \xrightarrow{d} \mathcal{N}(0, 1),
    $$

    and the two normalized components are asymptotically independent at the same energy $E$.

2. **Log-correlated Gaussian limit for smeared observables:** For every smooth test function $\varphi \in C_c^\infty(I, \mathbb{R})$, the integrated fluctuation $\int_I \varphi(E)\bigl(\operatorname{Re} L_N(E) - \mathbb{E}[\operatorname{Re} L_N(E)]\bigr)\, dE$ converges in distribution as $N \to \infty$ to a centered Gaussian with covariance kernel

    $$
    K_\beta(E_1, E_2) = \frac{1}{\beta} \log\frac{1}{|E_1 - E_2|} + \frac{\kappa_4}{8} (E_1^2 - 2)(E_2^2 - 2) + \frac{w_2 - 2/\beta}{4} E_1 E_2, \qquad E_1, E_2 \in I,\; E_1 \ne E_2.
    $$

    For GOE ($\beta = 1$) and GUE ($\beta = 2$), both $\kappa_4 = 0$ and $w_2 - 2/\beta = 0$ vanish identically, leaving the exact pure logarithmic kernel $\frac{1}{\beta}\log|E_1 - E_2|^{-1}$ on $(-2, 2)$ (for general one-cut regular potentials $V$, the smooth bounded non-singular part depends on the equilibrium measure $\mu_V$).

## Depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Log-correlated Gaussian field](../../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)

## Proof depends on

- [Semicircle distribution defined by its density](../semicircle-real.md)
- [Log-correlated Gaussian field](../../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Wigner's semicircle law via the Stieltjes transform and Schur complement](../spectral-laws-and-dyson-bm/semicircle-law-via-stieltjes-transform.md)

## Sources

- P. Bourgade and K. Mody, *Gaussian fluctuations of the determinant of Wigner matrices*, Electron. J. Probab. 24 (2019), no. 96, 1–28, [DOI](https://doi.org/10.1214/19-EJP356), Section 1, Theorem 1.2.
- P. Bourgade, K. Mody, and M. Pain, *Optimal local law and central limit theorem for $\beta$-ensembles*, Comm. Math. Phys. 390 (2022), no. 3, 1017–1079, [DOI](https://doi.org/10.1007/s00220-022-04311-2), Section 1, Theorem 1.1 and Corollary 1.4.
- A. Lytova and L. Pastur, *Central limit theorem for linear eigenvalue statistics of random matrices with independent entries*, Ann. Probab. 37 (2009), no. 5, 1778–1840, [DOI](https://doi.org/10.1214/09-AOP452), Theorem 1.1 (exact $\kappa_4$ and $w_2$ covariance corrections).
