# Correlation functions of a one-dimensional beta-ensemble

The $n$-point correlation function of a one-dimensional $\beta$-ensemble is the density of the joint law of $n$ of its $N$ exchangeable points.

Let $N \ge 1$, $\beta > 0$, and let $V$ satisfy the growth and continuity hypotheses of the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$. Write $p_{N,\beta,V}$ for the normalized, exchangeable density on $\mathbb R^N$ from that definition.

For $1 \le n \le N$, the **$n$-point correlation function** of $\mathbb{P}_{N,\beta,V}$ is the function $\rho_n^{(N)} : \mathbb{R}^n \to [0, \infty]$ given by

$$
\rho_n^{(N)}(x_1, \dots, x_n) := \int^-_{\mathbb{R}^{N-n}} p_{N,\beta,V}(x_1, \dots, x_n, x_{n+1}, \dots, x_N)\, dx_{n+1} \cdots dx_N,
$$

where $\int^-$ is the lower Lebesgue integral and $\rho_N^{(N)} := p_{N,\beta,V}$. If $(X_1,\ldots,X_N)$ has the exchangeable law $\mathbb{P}_{N,\beta,V}$, this is the density of $(X_1,\ldots,X_n)$, with $\int^-_{\mathbb{R}^n} \rho_n^{(N)} = 1$ and no factor $N!/(N-n)!$. The sources obtain this same density by symmetrizing their law of the ordered points before taking the marginal; they do not take the first $n$ points of the ordered vector. For the [Gaussian $\beta$-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md), the β-ensemble with $V(x) = x^2/2$, the correlation functions are written $\rho_{\mathrm{Gauss},n}^{(N)}$.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [The Gaussian β-ensemble](../../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)
- [Lower Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5), §2, equation (2.6) and the symmetrized measure $\tilde\mu^{(N)}$ after it, pp. 5–6.
- P. Bourgade, L. Erdős and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478); read in [arXiv:1201.2283v2](https://arxiv.org/abs/1201.2283v2), §1, equation (1.5), p. 3.
