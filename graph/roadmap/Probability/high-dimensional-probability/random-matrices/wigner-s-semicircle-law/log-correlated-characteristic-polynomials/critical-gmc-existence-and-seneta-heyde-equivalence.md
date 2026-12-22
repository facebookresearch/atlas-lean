# Existence of 1D critical Gaussian multiplicative chaos and Seneta–Heyde equivalence

For a one-dimensional $\star$-scale invariant log-correlated Gaussian field, the derivative martingale $D_\varepsilon$ converges to a nondegenerate, atomless positive Radon measure $\mu'$, and the Seneta–Heyde measures $\sqrt{\log(1/\varepsilon)}\, M_{\sqrt{2}, \varepsilon}$ converge to $\sqrt{\frac{2}{\pi}}\, \mu'$.

Let $D \subset \mathbb{R}$ be a bounded open interval (or $S^1$), and let $(h_\varepsilon)_{\varepsilon \in (0, 1)}$ be a 1D $\star$-scale invariant cutoff family of a unit-coefficient log-correlated Gaussian field $h$ on $D$ with covariance

$$
K_\varepsilon(x, y) = \int_\varepsilon^1 \frac{k((x - y)/u)}{u}\, du, \qquad x, y \in D,
$$

where $k : \mathbb{R} \to \mathbb{R}$ is smooth, even, positive definite, compactly supported, and normalized by $k(0) = 1$ (smooth mollifier approximations and kernels $K(x, y) = \log|x - y|^{-1} + g(x, y)$ whose continuous correction $g$ meets the regularity conditions of Junnila–Saksman 2017 and Powell 2018 yield the same limit). Then at $\gamma_c = \sqrt{2}$:

1. **Convergence of the derivative martingale:** As $\varepsilon \downarrow 0$, the signed random measures $D_\varepsilon(dx)$ converge almost surely (along dyadic scales, and in probability as $\varepsilon \downarrow 0$) in the weak topology of Radon measures on $D$ to a **positive, atomless, nondegenerate** random Radon measure $\mu'$ satisfying $\mu'(U) > 0$ almost surely for every nonempty open set $U \subset D$ and $\mathbb{E}[\mu'(K)^q] < \infty$ for all compact $K \subset D$ and all $q < 1$, while $\mathbb{E}[\mu'(U)] = +\infty$.

2. **Seneta–Heyde equivalence:** As $\varepsilon \downarrow 0$, the positive Seneta–Heyde approximations converge in probability in the weak topology of Radon measures on $D$ to the same measure up to the explicit constant $\sqrt{2/\pi}$:

    $$
    \sqrt{\log(1/\varepsilon)}\, M_{\sqrt{2}, \varepsilon}(dx) \xrightarrow{\mathbb{P}} \sqrt{\frac{2}{\pi}}\, \mu'(dx).
    $$

## Depends on

- [Critical Gaussian multiplicative chaos and the derivative martingale](critical-gaussian-multiplicative-chaos-derivative-martingale.md)

## Proof depends on

- [Critical Gaussian multiplicative chaos and the derivative martingale](critical-gaussian-multiplicative-chaos-derivative-martingale.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../../../../random-fields/gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [Degeneracy of Gaussian multiplicative chaos for $\gamma > \sqrt{2d}$](../../../../random-fields/gaussian-multiplicative-chaos/gmc-degeneracy-for-supercritical-gamma.md)

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Critical Gaussian multiplicative chaos: Convergence of the derivative martingale*, Ann. Probab. 42 (2014), no. 5, 1769–1808, [DOI](https://doi.org/10.1214/13-AOP890), Section 4, Theorem 4 and Theorem 5 ($\star$-scale invariant fields).
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), no. 1, 283–330, [DOI](https://doi.org/10.1007/s00220-014-2000-6), Section 2, Theorem 1 (Seneta–Heyde equivalence).
- J. Junnila and E. Saksman, *Uniqueness of critical Gaussian chaos*, Electron. J. Probab. 22 (2017), no. 11, 1–31, [DOI](https://doi.org/10.1214/17-EJP28) (mollifier uniqueness).
- E. Powell, *Critical Gaussian chaos: convergence and uniqueness in the derivative normalisation*, Electron. J. Probab. 23 (2018), no. 31, 1–26, [DOI](https://doi.org/10.1214/18-EJP157) (mollifier convergence).
