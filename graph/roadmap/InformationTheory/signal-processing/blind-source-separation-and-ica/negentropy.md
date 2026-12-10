# Negentropy of a continuous random vector

The negentropy of an absolutely continuous random vector with positive-definite covariance is the excess of the differential entropy of the matching-covariance Gaussian law over the vector's own differential entropy.

**Definition.** Let $X$ be an $\mathbb{R}^d$-valued random vector ($d \ge 1$) whose distribution has a Lebesgue density $p_X$ on $\mathbb{R}^d$, finite mean $\mu = \mathbb{E}[X]$, symmetric positive-definite covariance matrix $\Sigma = \operatorname{Cov}(X) \succ 0$, and finite differential entropy $h(X) = -\int_{\mathbb{R}^d} p_X(x) \log p_X(x)\,dx \in (-\infty, \infty)$ (with natural logarithms). Let $X_{\mathrm{gauss}} \sim \mathcal{N}(\mu, \Sigma)$ be the Gaussian random vector with the same mean and covariance, whose differential entropy is

$$
h(X_{\mathrm{gauss}}) = \frac{1}{2}\log\bigl((2\pi e)^d \det \Sigma\bigr).
$$

The **negentropy** of $X$ is defined as

$$
J(X) = h(X_{\mathrm{gauss}}) - h(X).
$$

Negentropy measures statistical non-Gaussianity on an information-theoretic scale and serves as a standard non-Gaussianity contrast functional for independent component analysis.

## Depends on

- [Differential entropy and Gaussian maximum entropy](../../channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Proof depends on

- [Differential entropy and Gaussian maximum entropy](../../channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 2.3, Equation (2.13), and Appendix A.2, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 5.5, [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
