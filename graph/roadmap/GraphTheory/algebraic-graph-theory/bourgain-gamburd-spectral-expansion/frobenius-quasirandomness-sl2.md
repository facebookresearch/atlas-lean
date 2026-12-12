# Frobenius representation lower bound and quasirandomness of $\mathrm{SL}_2(\mathbb{F}_p)$

Every nontrivial complex representation of $\mathrm{SL}_2(\mathbb{F}_p)$ ($p$ odd prime) has dimension at least $(p-1)/2$, forcing high eigenvalue multiplicities that convert $\ell^2$-flattening into a spectral gap.

Let $p$ be an odd prime and let $G = \mathrm{SL}_2(\mathbb{F}_p)$ (which has order $|G| = p(p^2 - 1)$).

1. **Frobenius representation degree bound:** Every nontrivial finite-dimensional complex representation $\rho : \mathrm{SL}_2(\mathbb{F}_p) \to \mathrm{GL}(V)$ satisfies

$$\dim_{\mathbb{C}} V \ge \frac{p - 1}{2}.$$

2. **Spectral-gap trace criterion:** Let $\mu$ be a symmetric probability measure on $G$, and let $T_\mu f = \mu * f$ be its convolution operator on $\ell^2(G)$, with largest nontrivial eigenvalue magnitude $\lambda_1(\mu) = \|T_\mu|_{1^\perp}\|_{\mathrm{op}}$. Because every nontrivial eigenspace is a nontrivial $G$-representation and therefore has dimension at least $(p - 1)/2$, taking the trace of $T_\mu^{2k}$ yields for every integer $k \ge 1$,

$$\frac{p - 1}{2} \lambda_1(\mu)^{2k} \le \mathrm{tr}(T_\mu^{2k}) - 1 = |G| \|\mu^{*k}\|_2^2 - 1.$$

Thus establishing $\|\mu^{*k}\|_2 \le |G|^{-1/2} p^\gamma$ with $\gamma < 1/2$ at a logarithmic step $k = O(\log p)$ immediately yields a uniform spectral gap $\lambda_1(\mu) \le 1 - \eta$.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17(3) (2008), 363–387, §4, [DOI: 10.1017/s0963548307008826](https://doi.org/10.1017/s0963548307008826).
- J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of $\mathrm{SL}_2(\mathbb{F}_p)$*, Ann. of Math. 167(2) (2008), 625–642, §4, [DOI: 10.4007/annals.2008.167.625](https://doi.org/10.4007/annals.2008.167.625).
