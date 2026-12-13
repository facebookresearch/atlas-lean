# Causality and invertibility criteria for ARMA processes

An ARMA equation has a causal stationary solution exactly when its autoregressive polynomial has no zeros in the closed unit disc, and the solution is invertible exactly when the moving-average polynomial has none there.

**Theorem (causality and invertibility).** Let $(Z_t)_{t \in \mathbb{Z}}$ be white noise with variance $\sigma^2 > 0$, and let $\phi(z) = 1 - \phi_1 z - \dots - \phi_p z^p$ and $\theta(z) = 1 + \theta_1 z + \dots + \theta_q z^q$ be real polynomials without common zeros. Consider the ARMA($p, q$) equations $\phi(B) X_t = \theta(B) Z_t$, where $B$ is the backward shift. Then: (i) a stationary solution exists if and only if $\phi(z) \ne 0$ for $|z| = 1$, and it is then unique; (ii) the solution is causal, i.e. $X_t = \sum_{j \ge 0} \psi_j Z_{t-j}$ with $\sum_j |\psi_j| < \infty$, if and only if $\phi(z) \ne 0$ for all $|z| \le 1$, and then

$$
\sum_{j=0}^{\infty} \psi_j z^j = \frac{\theta(z)}{\phi(z)}, \qquad |z| \le 1;
$$

(iii) the solution is invertible, i.e. $Z_t = \sum_{j \ge 0} \pi_j X_{t-j}$ with $\sum_j |\pi_j| < \infty$, if and only if $\theta(z) \ne 0$ for all $|z| \le 1$, and then $\sum_j \pi_j z^j = \phi(z)/\theta(z)$ for $|z| \le 1$.

## Expansion

The node needs: absolutely summable linear filters and their action on stationary sequences; the Laurent expansion of $1/\phi(z)$ on an annulus containing the unit circle, which is a power series exactly when $\phi$ has no zeros in the closed disc; the identity that applying $\phi(B)$ to the filtered noise reproduces $\theta(B)Z_t$; and, for necessity, the computation of the spectral density $\sigma^2|\theta(e^{-i\lambda})|^2/(2\pi|\phi(e^{-i\lambda})|^2)$ and the fact that a causal representation forces analyticity of $\theta/\phi$ in the disc, using the no-common-zeros assumption.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Stability and causal moving-average representation of MVAR(p)](../../../../InformationTheory/signal-processing/multivariate-connectivity-and-spectral-granger/mvar-causality-and-companion-stability.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorems 3.1.1 and 3.1.2, <https://doi.org/10.1007/978-1-4419-0320-4>.
