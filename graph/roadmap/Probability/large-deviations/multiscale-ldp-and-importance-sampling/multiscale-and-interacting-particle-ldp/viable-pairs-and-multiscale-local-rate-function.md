# Viable pairs and multiscale local rate functions

In the weak-convergence approach to multiscale large deviations, a viable pair $(\psi, P)$ couples an absolutely continuous slow trajectory $\psi$ with an occupation measure $P$ on control, fast phase, and time that is invariant for the regime-dependent fast generator.

Fix $T > 0$, $x_0 \in \mathbb{R}^d$, $\mathcal{Y} = \mathbb{T}^d$, and $\mathcal{Z} = \mathbb{R}^d$, and let $\mathcal{M}_T(\mathcal{Z} \times \mathcal{Y})$ be the space of positive Borel measures $P$ on $\mathcal{Z} \times \mathcal{Y} \times [0, T]$ with Lebesgue time marginal $P(\mathcal{Z} \times \mathcal{Y} \times [0, t]) = t$ for every $t \in [0, T]$ (so $P(dz\,dy\,dt) = P_t(dz\,dy)\,dt$ with $P_t \in \mathcal{P}(\mathcal{Z} \times \mathcal{Y})$). For Regime $i \in \{1, 2, 3\}$ of the locally periodic multiscale diffusion, let $(\lambda_i, \mathcal{L}^i)$ be:

1. **Regime 1 ($\varepsilon/\delta \to \infty$, with centering $\int b\,\mu_x = 0$ and cell corrector $\mathcal{L}^1_x \chi = -b$):** $\mathcal{L}^1_x = b \cdot \nabla_y + \frac{1}{2}\sigma\sigma^\top : \nabla_y^2$ on $C^2(\mathbb{T}^d)$, and $\lambda_1(x, y, z) = \bigl(I_d + \nabla_y \chi(x, y)\bigr)\bigl(c(x, y) + \sigma(x, y) z\bigr)$.
2. **Regime 2 ($\varepsilon/\delta \to \gamma \in (0, \infty)$):** $\mathcal{L}^2_{z,x} = [\gamma b + c + \sigma z] \cdot \nabla_y + \frac{\gamma}{2}\sigma\sigma^\top : \nabla_y^2$ on $C^2(\mathbb{T}^d)$, and $\lambda_2(x, y, z) = \gamma b(x, y) + c(x, y) + \sigma(x, y) z$.
3. **Regime 3 ($\varepsilon/\delta \to 0$):** $\mathcal{L}^3_{z,x} = [c + \sigma z] \cdot \nabla_y$ on $C^1(\mathbb{T}^d)$, and $\lambda_3(x, y, z) = c(x, y) + \sigma(x, y) z$.

A pair $(\psi, P) \in C([0, T], \mathbb{R}^d) \times \mathcal{M}_T(\mathcal{Z} \times \mathcal{Y})$ is a **viable pair** for Regime $i$, written $(\psi, P) \in \mathcal{V}_{(\lambda_i, \mathcal{L}^i)}$, if $\psi$ is absolutely continuous with $\psi(0) = x_0$, $\int_{\mathcal{Z}\times\mathcal{Y}\times[0,T]} |z|^2\,P(dz\,dy\,dt) < \infty$, and for all $t \in [0, T]$:

$$
\psi(t) = x_0 + \int_{\mathcal{Z} \times \mathcal{Y} \times [0, t]} \lambda_i(\psi(s), y, z)\, P(dz\,dy\,ds),
$$

and for every test function $f \in \mathcal{D}(\mathcal{L}^i)$,

$$
\int_{\mathcal{Z} \times \mathcal{Y} \times [0, t]} \mathcal{L}^i_{z, \psi(s)} f(y)\, P(dz\,dy\,ds) = 0.
$$

The **multiscale local rate function** $L_i(x, \beta)$ for velocity $\beta \in \mathbb{R}^d$ at state $x \in \mathbb{R}^d$ is the static fiber infimum

$$
L_i(x, \beta) := \inf \left\{ \frac{1}{2} \int_{\mathcal{Z} \times \mathcal{Y}} |z|^2\, \Theta(dz\,dy) : \Theta \in \mathcal{P}(\mathcal{Z} \times \mathcal{Y}),\; \int \lambda_i(x, y, z)\,\Theta = \beta,\; \int \mathcal{L}^i_{z, x} f(y)\,\Theta = 0\;\forall f \right\}.
$$

## Depends on

- [Two-scale locally periodic small-noise diffusion and interaction regimes](two-scale-small-noise-diffusion-and-scaling-regimes.md)
- [Rate function](../../large-deviation-principle/is-rate-function.md)

## Proof depends on

- [Two-scale locally periodic small-noise diffusion and interaction regimes](two-scale-small-noise-diffusion-and-scaling-regimes.md)
- [Rate function](../../large-deviation-principle/is-rate-function.md)

## Sources

- P. Dupuis and K. Spiliopoulos, *Large deviations for multiscale diffusion via weak convergence methods*, Stochastic Process. Appl. 122 (2012), 1947–1987, Section 2 (Definitions 2.5–2.7), Section 5 (Equation (5.1)), and Section 6.1 (arXiv:1011.5933v1), [Elsevier](https://doi.org/10.1016/j.spa.2011.12.006), [arXiv:1011.5933v1](https://arxiv.org/abs/1011.5933v1).
