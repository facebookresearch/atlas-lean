# Correlation functions of a one-dimensional beta-ensemble

The $n$-point correlation function of a one-dimensional $\beta$-ensemble is the density of the joint law of $n$ of its $N$ exchangeable points.

Let $N \ge 1$, $\beta > 0$, and let $V$ be a potential for which the [one-dimensional $\beta$-ensemble](general-one-dimensional-beta-ensemble.md) $\mathbb{P}_{N,\beta,V}$ is defined. Write $p_{N,\beta,V}$ for its density on $\mathbb{R}^N$:

$$
p_{N,\beta,V}(\lambda_1, \dots, \lambda_N) = \frac{1}{Z_{N,\beta,V}} \prod_{1 \le i < j \le N} |\lambda_i - \lambda_j|^\beta \exp\!\left(-\frac{\beta N}{2} \sum_{i=1}^N V(\lambda_i)\right).
$$

For $1 \le n \le N$, the **$n$-point correlation function** of $\mathbb{P}_{N,\beta,V}$ is the function $\rho_n^{(N)} : \mathbb{R}^n \to [0, \infty]$ given by

$$
\rho_n^{(N)}(x_1, \dots, x_n) := \int_{\mathbb{R}^{N-n}} p_{N,\beta,V}(x_1, \dots, x_n, x_{n+1}, \dots, x_N)\, dx_{n+1} \cdots dx_N,
$$

with $\rho_N^{(N)} := p_{N,\beta,V}$. It is the density of the law of $(\lambda_1, \dots, \lambda_n)$ under $\mathbb{P}_{N,\beta,V}$, so $\int_{\mathbb{R}^n} \rho_n^{(N)} = 1$; no factor $N!/(N-n)!$ is included. The sources list the points in increasing order, $\lambda_1 \le \dots \le \lambda_N$, and take the marginal of the symmetrized law on $\mathbb{R}^N$; that symmetrized law has density $p_{N,\beta,V}$. For the [Gaussian $\beta$-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md), the β-ensemble with $V(x) = x^2/2$, the correlation functions are written $\rho_{\mathrm{Gauss},n}^{(N)}$.

## Depends on

- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)
- [The Gaussian β-ensemble](../../../large-deviations/ben-arous-guionnet-large-deviations/beta-ensemble.md)

## Proof depends on

None.

## Sources

- P. Bourgade, L. Erdős and H.-T. Yau, *Universality of general $\beta$-ensembles*, Duke Math. J. 163 (2014), no. 6, 1127–1190, [DOI](https://doi.org/10.1215/00127094-2649752); read in [arXiv:1104.2272v5](https://arxiv.org/abs/1104.2272v5), §2, equation (2.6) and the symmetrized measure $\tilde\mu^{(N)}$ after it, pp. 5–6.
- P. Bourgade, L. Erdős and H.-T. Yau, *Bulk universality of general $\beta$-ensembles with non-convex potential*, J. Math. Phys. 53 (2012), no. 9, 095221, [DOI](https://doi.org/10.1063/1.4751478); read in [arXiv:1201.2283v2](https://arxiv.org/abs/1201.2283v2), §1, equation (1.5), p. 3.
