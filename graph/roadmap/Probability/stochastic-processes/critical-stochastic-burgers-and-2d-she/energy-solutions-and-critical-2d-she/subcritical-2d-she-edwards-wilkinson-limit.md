# Subcritical 2D SHE and Edwards–Wilkinson Gaussian fluctuations

Throughout the subcritical regime $\hat{\beta} \in (0, \sqrt{2\pi})$, the rescaled spatial fluctuations $\sqrt{\log \varepsilon^{-1}}(u_\varepsilon - 1)$ of the mollified 2D SHE converge to a Gaussian Edwards–Wilkinson additive stochastic heat equation with variance amplified by $(1 - \hat{\beta}^2 / (2\pi))^{-1}$.

Let $u_\varepsilon$ solve the mollified 2D stochastic heat equation $\partial_t u_\varepsilon = \frac{1}{2}\Delta u_\varepsilon + \beta_\varepsilon u_\varepsilon \xi_\varepsilon$ on $[0, \infty) \times \mathbb{R}^2$ with flat initial condition $u_\varepsilon(0, \cdot) \equiv 1$ and subcritical coupling $\beta_\varepsilon = \hat{\beta} (\log \varepsilon^{-1})^{-1/2}$, where $0 < \hat{\beta} < \hat{\beta}_c = \sqrt{2\pi}$.

**Theorem (Caravenna–Sun–Zygouras subcritical 2D Edwards–Wilkinson limit).** For every fixed $t > 0$ and every test function $\psi \in C^\infty_c(\mathbb{R}^2)$, as $\varepsilon \downarrow 0$ the rescaled fluctuation field

$$
X^\varepsilon_t(\psi) := \sqrt{\log \varepsilon^{-1}} \int_{\mathbb{R}^2} \bigl(u_\varepsilon(t, x) - 1\bigr)\, \psi(x)\, dx
$$

converges in distribution to $\int_{\mathbb{R}^2} U(t, x)\,\psi(x)\,dx$, where $U$ is the solution of the linear additive **2D Edwards–Wilkinson equation**

$$
\partial_t U = \frac{1}{2} \Delta U + \nu_{\mathrm{eff}}(\hat{\beta})\, \xi, \qquad U(0, \cdot) = 0,
$$

with explicitly enhanced effective noise strength

$$
\nu_{\mathrm{eff}}(\hat{\beta}) := \frac{\hat{\beta}}{\sqrt{1 - \hat{\beta}^2 / (2\pi)}}.
$$

Moreover, the same Gaussian Edwards–Wilkinson limit holds for the centered 2D KPZ height $\log u_\varepsilon - \mathbb{E}[\log u_\varepsilon]$ throughout the subcritical regime $\hat{\beta} < \sqrt{2\pi}$.

## Depends on

- [Mollified 2D stochastic heat equation and critical logarithmic coupling phase transition](mollified-2d-stochastic-heat-equation-and-critical-coupling.md)

## Proof depends on

- [Mollified 2D stochastic heat equation and critical logarithmic coupling phase transition](mollified-2d-stochastic-heat-equation-and-critical-coupling.md)

## Sources

- F. Caravenna, R. Sun, and N. Zygouras, *Universality in marginally relevant disordered systems*, Ann. Appl. Probab. 27 (2017), 3050–3112, Theorem 2.15, [Project Euclid](https://doi.org/10.1214/17-AAP1276).
- F. Caravenna, R. Sun, and N. Zygouras, *The two-dimensional KPZ equation in the entire subcritical regime*, Ann. Probab. 48 (2020), 1086–1127, Theorem 1.1, [Project Euclid](https://doi.org/10.1214/19-AOP1383).
