# Bulk gap universality for beta-ensembles with uniformly convex analytic potential

For a real-analytic potential with $\inf V'' > 0$ and every $\beta > 0$, the distribution of the gaps of a one-dimensional $\beta$-ensemble at a bulk energy, averaged over $N^k$ consecutive gaps ($0 < k \le \frac12$) and rescaled by the equilibrium density, agrees in the limit with that of the Gaussian $\beta$-ensemble at any bulk energy.

Let $\beta > 0$ and let $V : \mathbb{R} \to \mathbb{R}$ be real analytic with $\inf_{x \in \mathbb{R}} V''(x) > 0$. For $N \ge 1$, let $\lambda_1 \le \dots \le \lambda_N$ be the points of the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$, listed in increasing order, and write $\mathbb{E}_V$ for the expectation. The [equilibrium measure](frostman-variational-characterization-equilibrium-measure.md) $\mu_V$ of $V$, the minimizer of the [weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md) $I_V$, is supported on a single interval $[A, B]$ and has a density $\rho_V$. Write $\mathbb{E}_{\mathrm{Gauss}}$ for the expectation with respect to the [Gaussian $\beta$-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md), whose points $\lambda_1 \le \dots \le \lambda_N$ are also listed in increasing order and whose equilibrium density is the [semicircle density](../semicircle-pdfreal.md) $\rho_{\mathrm{sc}}(x) = \frac{1}{2\pi}\sqrt{(4 - x^2)_+}$.

Let $G : \mathbb{R} \to \mathbb{R}$ be smooth and compactly supported, let $E \in (A, B)$ and $E' \in (-2, 2)$, and define $L$ and $L'$ by

$$
\frac{L}{N} = \int_A^E \rho_V(x)\, dx, \qquad \frac{L'}{N} = \int_{-2}^{E'} \rho_{\mathrm{sc}}(x)\, dx.
$$

Fix $0 < k \le \frac12$, put $K = N^k$, and let $I = \mathbb{N} \cap [L + 1, L + K]$ and $I' = \mathbb{N} \cap [L' + 1, L' + K]$. Then

$$
\lim_{N \to \infty} \left| \mathbb{E}_V \frac{1}{K \rho_V(E)} \sum_{i \in I} G\!\left(\frac{N(\lambda_i - \lambda_{i+1})}{\rho_V(E)}\right) - \mathbb{E}_{\mathrm{Gauss}} \frac{1}{K \rho_{\mathrm{sc}}(E')} \sum_{i \in I'} G\!\left(\frac{N(\lambda_i - \lambda_{i+1})}{\rho_{\mathrm{sc}}(E')}\right) \right| = 0.
$$

## Remarks

The source's claims beyond the statement above. With $\rho_n^{(N)}$ and $\rho_{\mathrm{Gauss},n}^{(N)}$ the [correlation functions](beta-ensemble-correlation-functions.md) of $\mathbb{P}_{N,\beta,V}$ and of the Gaussian $\beta$-ensemble, and $\varrho$ the equilibrium density, Bourgade, Erdős and Yau (2014), Corollary 2.2, p. 6: "Under the assumption of Theorem 2.1 and with the same notations, for any smooth test functions $O$ with compact support and for any $0 < k \le \frac12$, we have, with $s := N^{-1+k}$, that

$$
\lim_{N\to\infty} \int d\alpha_1 \cdots d\alpha_n\, O(\alpha_1, \dots, \alpha_n) \left[ \int_{E-s}^{E+s} \frac{dx}{2s} \frac{1}{\varrho(E)^n} \rho_n^{(N)}\Bigl(x + \frac{\alpha_1}{N\varrho(E)}, \dots, x + \frac{\alpha_n}{N\varrho(E)}\Bigr) - \int_{E'-s}^{E'+s} \frac{dx}{2s} \frac{1}{\varrho_{sc}(E)^n} \rho_{\mathrm{Gauss},n}^{(N)}\Bigl(x + \frac{\alpha_1}{N\varrho_{sc}(E)}, \dots, x + \frac{\alpha_n}{N\varrho_{sc}(E)}\Bigr) \right] = 0."
$$

The source omits the proof of this corollary as "a standard argument".

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [Weighted logarithmic energy](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [Frostman theorem and Euler–Lagrange characterization of the equilibrium measure](frostman-variational-characterization-equilibrium-measure.md)
- [The Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Semicircle density](../semicircle-pdfreal.md)

## Proof depends on

- [Optimal bulk rigidity for beta-ensembles with uniformly convex analytic potential](optimal-bulk-rigidity-for-convex-analytic-beta-ensembles.md)
- [Local equilibrium of log-gases: optimal rigidity implies bulk gap universality](local-equilibrium-and-bulk-gap-universality-from-rigidity.md)

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5): §2, equations (2.1)–(2.2), Theorem 2.1 and equation (2.3), pp. 4–5; Corollary 2.2, p. 6; §3, properties (a)–(c) of the equilibrium measure, p. 7; proof of Theorem 2.1 from Theorem 3.1, Proposition 4.2 and Theorem 4.4, p. 31.
