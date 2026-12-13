# Mollified 2D stochastic heat equation and critical logarithmic coupling phase transition

In critical dimension $d = 2$, the multiplicative stochastic heat equation with spatially mollified white noise and coupling $\beta_\varepsilon = \hat{\beta}/\sqrt{\log \varepsilon^{-1}}$ undergoes an $L^2$ phase transition at the sharp critical threshold $\hat{\beta}_c = \sqrt{2\pi}$.

Let $\xi$ be space-time white noise on $[0, \infty) \times \mathbb{R}^2$, let $\varphi \in C^\infty_c(\mathbb{R}^2)$ be a smooth symmetric probability density ($\int_{\mathbb{R}^2} \varphi = 1$), and set $\xi_\varepsilon(t, x) := (\varphi_\varepsilon * \xi)(t, x)$ with $\varphi_\varepsilon(x) = \varepsilon^{-2}\varphi(x/\varepsilon)$ and covariance $R_\varepsilon(x - y) = (\varphi_\varepsilon * \varphi_\varepsilon)(x - y)$. For a coupling sequence $\beta_\varepsilon > 0$ and flat initial condition $u_\varepsilon(0, \cdot) \equiv 1$, consider the Itô **mollified 2D stochastic heat equation**

$$
\partial_t u_\varepsilon = \frac{1}{2} \Delta u_\varepsilon + \beta_\varepsilon\, u_\varepsilon\, \xi_\varepsilon, \qquad u_\varepsilon(0, x) = 1.
$$

Under the **logarithmic attenuation scaling** $\beta_\varepsilon := \hat{\beta}\, (\log \varepsilon^{-1})^{-1/2}$ with parameter $\hat{\beta} > 0$, expanding $u_\varepsilon(t, x)$ in a Wiener–Itô chaos series yields the exact second moment in terms of the two-dimensional renewal integral of the heat kernel $g_t(z) = \frac{1}{2\pi t} e^{-|z|^2/(2t)}$.

**Theorem (Critical coupling threshold for 2D SHE).** For every $t > 0$ and $x \in \mathbb{R}^2$:

$$
\lim_{\varepsilon \downarrow 0} \mathbb{E}\bigl[u_\varepsilon(t, x)^2\bigr] = \begin{cases} \dfrac{1}{1 - \hat{\beta}^2 / (2\pi)} < \infty & \text{if } \hat{\beta} < \sqrt{2\pi}, \\[10pt] +\infty & \text{if } \hat{\beta} \ge \sqrt{2\pi}. \end{cases}
$$

Thus $\hat{\beta}_c := \sqrt{2\pi}$ separates the **subcritical regime** ($\hat{\beta} < \sqrt{2\pi}$), the **critical window** ($\hat{\beta} = \sqrt{2\pi} + O((\log \varepsilon^{-1})^{-1})$), and the **supercritical regime** ($\hat{\beta} > \sqrt{2\pi}$).

## Depends on

- [Space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)
- [Wiener chaos series of the multiplicative SHE started from a point](../../stochastic-heat-equation-and-kpz/she-chaos-series-from-a-point.md)

## Proof depends on

- [Space-time white noise](../../stochastic-heat-equation-and-kpz/space-time-white-noise-and-walsh-integral.md)
- [Wiener chaos series of the multiplicative SHE started from a point](../../stochastic-heat-equation-and-kpz/she-chaos-series-from-a-point.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *Universality in marginally relevant disordered systems*, Ann. Appl. Probab. 27 (2017), 3050–3112, Section 2, Theorem 2.13, [Project Euclid](https://doi.org/10.1214/17-AAP1276).
- F. Caravenna, R. Sun, and N. Zygouras, *On the moments of the (2+1)-dimensional directed polymer and stochastic heat equation in the critical window*, Comm. Math. Phys. 372 (2019), 385–440, Section 1, [Springer](https://doi.org/10.1007/s00220-019-03527-z).
