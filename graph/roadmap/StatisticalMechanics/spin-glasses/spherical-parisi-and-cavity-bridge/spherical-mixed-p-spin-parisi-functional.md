# Parisi functional of the spherical mixed p-spin model

For a mixture $\xi$ and a step distribution function $x$ on $[0, 1]$, the spherical Parisi functional $\mathcal P(x)$ is an infimum over a parameter $b$ of an explicit expression in the steps of $x$.

**Definition (Chen).** Let $\xi(x) = \sum_{p \ge 1} \beta_p^2 x^p$ with $\beta_p \ge 0$ and $\sum_{p \ge 1} 2^p \beta_p^2 < \infty$, and let $\theta(x) = x \xi'(x) - \xi(x)$. For $k \ge 1$, let $\mathbf m = (m_\ell)_{0 \le \ell \le k}$ and $\mathbf q = (q_\ell)_{0 \le \ell \le k+1}$ satisfy

$$0 = m_0 \le m_1 \le \dots \le m_{k-1} \le m_k = 1, \qquad 0 = q_0 \le q_1 \le \dots \le q_k \le q_{k+1} = 1.$$

The triplet $(k, \mathbf m, \mathbf q)$ is the distribution function $x$ on $[0, 1]$ with $x(q) = m_\ell$ for $q_\ell \le q < q_{\ell+1}$, $0 \le \ell \le k$, and $x(1) = 1$. For $1 \le \ell \le k$ let

$$d_\ell = \sum_{\ell \le p \le k} m_p \bigl(\xi'(q_{p+1}) - \xi'(q_p)\bigr),$$

and for $b > d_1$ let $D_\ell = b - d_\ell$ for $1 \le \ell \le k$ and $D_{k+1} = b$. The *Parisi functional* is

$$\mathcal P(x) = \inf_{b > d_1} \frac12 \Bigl(b - 1 - \log b + \frac{\xi'(q_1)}{D_1} + \sum_{1 \le \ell \le k} \frac{1}{m_\ell} \log \frac{D_{\ell+1}}{D_\ell} - \sum_{1 \le \ell \le k} m_\ell \bigl(\theta(q_{\ell+1}) - \theta(q_\ell)\bigr)\Bigr).$$

Since $d_1 \ge d_2 \ge \dots \ge d_k \ge 0$, every $D_\ell$ is positive. Since $D_\ell = D_{\ell+1} - m_\ell\bigl(\xi'(q_{\ell+1}) - \xi'(q_\ell)\bigr)$, a term with $m_\ell = 0$ is read as its limit as $m_\ell \downarrow 0$,

$$\frac{1}{m_\ell} \log \frac{D_{\ell+1}}{D_\ell} = \frac{\xi'(q_{\ell+1}) - \xi'(q_\ell)}{D_{\ell+1}} \qquad (m_\ell = 0),$$

so that $\mathcal P(x)$ depends only on the distribution function $x$ and not on the triplet chosen to describe it.

## Depends on

None.

## Proof depends on

None: a definition has no proof.

## Remarks

The source's claims beyond the statement above. "One may think of the triplet $(k, \mathbf m, \mathbf q)$ as a distribution function $x$ on $[0,1]$." The functional $\mathcal P$ "is the limit of the Parisi functional described below", the functional $\mathcal P_M$ built from $M$ Gaussian cavity fields: "A series of nontrivial applications of elementary large deviation principle implies $\mathcal P(x) = \lim_{M \to \infty} \mathcal P_M(x)$ (see Proposition 3.1 [16])", where [16] is M. Talagrand, "Free energy of the spherical mean field model", *Probability Theory and Related Fields* 134 (2006) (§1).

## Sources

- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580); numbering of arXiv:1204.5115v1 ([arXiv](https://arxiv.org/abs/1204.5115v1)): §1, the definition of $\mathcal P$ before Theorem 1. The source leaves the case $m_\ell = 0$ implicit; the reading above is its limit, as for the term $\xi'(q_1)/D_1$ at $m_0 = 0$, and matches the source's convention $X_p^M = \mathbb E_p X_{p+1}^M$ when $m_p = 0$ for the functional $\mathcal P_M$ whose limit $\mathcal P$ is.
