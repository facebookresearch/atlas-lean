# Multivariate autoregressive process of order $p$

Let $(\Omega, \mu)$ be a measure space,
let $d$ and $p$ be natural numbers, let $A_1, \dots, A_p$ and $\Sigma$ be real $d \times d$
matrices, and let $(\varepsilon_t)_{t \in \mathbb{Z}}$ and $(X_t)_{t \in \mathbb{Z}}$ be families of
maps from $\Omega$ to $\mathbb{R}^d$. Then $X$ is a $d$-channel multivariate autoregressive
process of order $p$, an $\mathrm{MVAR}(p)$ process, with coefficient matrices
$A_1, \dots, A_p$, innovations $\varepsilon$ and innovation covariance $\Sigma$, when $\mu$ is a
probability measure, $\Sigma$ is symmetric and positive definite, the innovations are white
noise (every coordinate of every $\varepsilon_t$ is square integrable,
$\mathbb{E}[\varepsilon_t] = 0$ and
$\mathbb{E}[\varepsilon_t \varepsilon_s^{\mathsf{T}}] = \delta_{ts}\,\Sigma$ for all
$t, s \in \mathbb{Z}$), every $X_t$ is measurable, and

$$
X_t = \sum_{k=1}^p A_k X_{t-k} + \varepsilon_t
$$

for every $t \in \mathbb{Z}$, at every point of $\Omega$.

## Sources

- introduced here, for the VAR model of A. Shojaie and E. B. Fox, *Granger causality: a review and recent advances*, arXiv:2105.02675v1 (the version read), (2) and (6), which is stated there for white-noise innovations with a covariance matrix $\Sigma$, with an order that may be finite or infinite and with no positivity condition on $\Sigma$.
- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005, Section 2.1 (not read; unverified).
- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, Section 11.3 (not read; unverified).
