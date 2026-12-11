# Exponential decay of correlations and central limit theorem for Gibbs states

The spectral gap of the Ruelle transfer operator implies exponential decay of correlations between Hölder and $L^1$ observables under the equilibrium state $\mu_\varphi$, strong mixing, and a central limit theorem for Birkhoff sums with Green–Kubo variance.

Let $(\Sigma_A^+, \sigma)$ be a topologically mixing one-sided SFT, let $\varphi \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$, and let $\mu_\varphi = h\nu$ be its unique Gibbs–equilibrium state.

**Exponential decay of correlations.** There exist constants $C > 0$ and $\gamma \in (0, 1)$ (determined by the spectral gap of $\mathcal{L}_\varphi$ on $\mathcal{F}_\theta$) such that for every $f \in \mathcal{F}_\theta(\Sigma_A^+)$, every $g \in L^1(\mu_\varphi)$, and every integer $n \ge 0$,

$$
\left|\int_{\Sigma_A^+} f \cdot (g \circ \sigma^n)\,d\mu_\varphi - \int_{\Sigma_A^+} f\,d\mu_\varphi \int_{\Sigma_A^+} g\,d\mu_\varphi\right| \le C \gamma^n \|f\|_\theta \|g\|_{L^1(\mu_\varphi)}.
$$

In particular, $(\Sigma_A^+, \sigma, \mu_\varphi)$ is strongly mixing and ergodic.

**Dynamical central limit theorem.** For every real $f \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$ with $\int f\,d\mu_\varphi = 0$, the Green–Kubo series

$$
\sigma_f^2 = \int f^2\,d\mu_\varphi + 2 \sum_{n=1}^{\infty} \int f \cdot (f \circ \sigma^n)\,d\mu_\varphi \ge 0
$$

converges absolutely, $\sigma_f^2 = 0$ if and only if $f = u \circ \sigma - u$ for some $u \in \mathcal{F}_\theta(\Sigma_A^+, \mathbb{R})$, and whenever $\sigma_f^2 > 0$,

$$
\frac{1}{\sqrt{n}} \sum_{k=0}^{n-1} f \circ \sigma^k \xrightarrow{d} \mathcal{N}(0, \sigma_f^2) \qquad (n \to \infty).
$$

## Depends on

- [Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type](ruelle-perron-frobenius-theorem.md)
- [Strong mixing](../../../Dynamics/ergodic-theory/mixing/is-mixing.md)

## Proof depends on

- [Ruelle–Perron–Frobenius theorem on mixing subshifts of finite type](ruelle-perron-frobenius-theorem.md)
- [Lasota–Yorke inequality for the Ruelle transfer operator](lasota-yorke-inequality-for-ruelle-operator.md)

## Sources

- W. Parry and M. Pollicott, *Zeta Functions and the Periodic Orbit Structure of Hyperbolic Dynamics*, Astérisque 187–188 (1990), Chapter 2 (pp. 27–28) and Chapter 4 (pp. 63–64), [NUMDAM](https://www.numdam.org/item/AST_1990__187-188__1_0/).
- V. Baladi, *Positive Transfer Operators and Decay of Correlations*, World Scientific (2000), Chapter 1, [World Scientific](https://doi.org/10.1142/3657).
- R. Bowen, *Equilibrium States and the Ergodic Theory of Anosov Diffeomorphisms*, 2nd rev. ed., Springer (2008), Chapter 1, [Springer](https://doi.org/10.1007/978-3-540-77695-6).
