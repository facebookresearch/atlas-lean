# Wick-renormalized powers of the 2D stochastic heat convolution on $\mathbb{T}^2$

On $\mathbb{T}^2$, the linear stochastic heat convolution $Z$ solving $(\partial_t - \Delta + 1) Z = \xi$ is distribution-valued with variance $c_\varepsilon = \frac{1}{4\pi}\log \varepsilon^{-1} + O(1)$, yet its Hermite-renormalized Wick powers $:Z_\varepsilon^n:$ converge in $C([0, T], \mathcal{C}^{-\kappa}(\mathbb{T}^2))$ for every $\kappa > 0$.

Let $\xi$ be space-time white noise on $\mathbb{R} \times \mathbb{T}^2$, let $\rho_\varepsilon(x) = \varepsilon^{-2} \rho(x/\varepsilon)$ be a smooth spatial mollifier ($\int_{\mathbb{T}^2} \rho = 1$), and let $Z_\varepsilon$ be the stationary solution of $(\partial_t - \Delta + 1) Z_\varepsilon = \rho_\varepsilon * \xi$ on $\mathbb{R} \times \mathbb{T}^2$. Because the fixed-time covariance operator of the unmollified stationary field $Z$ is $\frac{1}{2}(1 - \Delta)^{-1}$, whose Green's function on $\mathbb{T}^2$ diverges logarithmically as $G(x) = \frac{1}{4\pi} \log |x|^{-1} + O(1)$ near $x = 0$, the pointwise variance $c_\varepsilon := \mathbb{E}[Z_\varepsilon(t, x)^2]$ satisfies $c_\varepsilon = \frac{1}{4\pi}\log \varepsilon^{-1} + O(1) \to \infty$ as $\varepsilon \downarrow 0$.

**Theorem (Convergence of 2D Wick powers).** For every integer $n \ge 1$, every $T > 0$, every $\kappa > 0$, and every $p \in [1, \infty)$, the Hermite-renormalized Wick powers

$$
:\!Z_\varepsilon^n(t, x)\!: \;:= H_n\bigl(Z_\varepsilon(t, x);\, c_\varepsilon\bigr)
$$

converge in $L^p\bigl(\Omega; C([0, T], \mathcal{C}^{-\kappa}(\mathbb{T}^2))\bigr)$ as $\varepsilon \downarrow 0$ to a unique limit distribution $:\!Z^n\!: \;\in C([0, T], \mathcal{C}^{-\kappa}(\mathbb{T}^2))$ independent of the choice of mollifier $\rho$. The convergence relies on the Wick covariance identity $\mathbb{E}[:\!Z_\varepsilon^n(t, x)\!:\,:\!Z_\varepsilon^n(t, y)\!:] = n!\, G_\varepsilon(x - y)^n$, where the $n$-th power $G(x)^n \sim (\frac{1}{4\pi}\log |x|^{-1})^n$ remains integrable near the origin in $d = 2$ for every $n \ge 1$.

## Depends on

- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](wiener-chaos-and-wick-powers-of-gaussian-fields.md)
- [Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method](stochastic-convolution-and-factorization-method.md)

## Proof depends on

- [Wiener–Itô chaos decomposition, Wick powers, and Nelson hypercontractivity](wiener-chaos-and-wick-powers-of-gaussian-fields.md)
- [Stochastic convolution and Da Prato–Kwapień–Zabczyk factorization method](stochastic-convolution-and-factorization-method.md)

## Sources

- G. Da Prato and A. Debussche, *Strong solutions to the stochastic quantization equations*, Ann. Probab. 31 (2003), 1900–1916, Section 3, Lemma 3.2, [Project Euclid](https://doi.org/10.1214/aop/1068646370).
- J.-C. Mourrat and H. Weber, *Global well-posedness of the dynamic $\Phi^4$ model in the plane*, Ann. Probab. 45 (2017), 2398–2476, Section 3, [Project Euclid](https://doi.org/10.1214/16-AOP1116).
