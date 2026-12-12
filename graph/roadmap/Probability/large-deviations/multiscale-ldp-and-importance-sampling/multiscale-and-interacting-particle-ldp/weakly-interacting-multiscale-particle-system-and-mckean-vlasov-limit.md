# Weakly interacting multiscale particle system and homogenized McKean–Vlasov limit

A system of $N$ weakly interacting diffusions moving in a locally periodic fast environment satisfies a joint law of large numbers as $N \to \infty$ and $\varepsilon(N) \downarrow 0$: its empirical measure converges weakly to the Dirac mass at the homogenized McKean–Vlasov law.

Let $N \ge 1$, let $d, m \ge 1$, let $\varepsilon = \varepsilon(N) \downarrow 0$ as $N \to \infty$, and let $(W^i_t)_{i=1}^N$ be independent standard $m$-dimensional Brownian motions on $[0, 1]$. Consider the **locally periodic weakly interacting multiscale particle system** $(X^{i,N}_t)_{i=1}^N$ on $\mathbb{R}^d$ with empirical measure $\mu^N_t := \frac{1}{N}\sum_{i=1}^N \delta_{X^{i,N}_t} \in \mathcal{P}_2(\mathbb{R}^d)$ solving

$$
dX^{i,N}_t = \left[\frac{1}{\varepsilon}\, f\!\left(X^{i,N}_t, \frac{X^{i,N}_t}{\varepsilon}, \mu^N_t\right) + b\!\left(X^{i,N}_t, \frac{X^{i,N}_t}{\varepsilon}, \mu^N_t\right)\right] dt + \sigma\!\left(X^{i,N}_t, \frac{X^{i,N}_t}{\varepsilon}, \mu^N_t\right) dW^i_t,
$$

with deterministic initial positions $X^{i,N}_0 = x^{i,N}_0$ whose empirical measure $\mu^N_0$ converges in the $2$-Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$ to $\nu_0 \in \mathcal{P}_2(\mathbb{R}^d)$. Assume $f, b : \mathbb{R}^d \times \mathbb{T}^d \times \mathcal{P}_2(\mathbb{R}^d) \to \mathbb{R}^d$ and $\sigma : \mathbb{R}^d \times \mathbb{T}^d \times \mathcal{P}_2(\mathbb{R}^d) \to \mathbb{R}^{d \times m}$ are $1$-periodic in $y$, bounded, jointly continuous and Lipschitz in the sense $|g(x, y, \mu) - g(x', y', \mu')| \le L(|x - x'| + |y - y'| + W_2(\mu, \mu'))$ for $g = f, b, \sigma$ (Assumption (A2) of the source); for $g = f$ and $g = \sigma$, the derivatives $\nabla_x g$ and $\nabla_x \nabla_x g$ exist and are bounded, $g(x, y, \cdot)$ is fully $C^2$ and $\nabla_x g$ is $C^1$ in the sense of Lions, $\partial_\mu g$, $\nabla_x \partial_\mu g$ and $\partial_v \partial_\mu g$ are bounded in $L^2(\mu)$ and $\partial_\mu^2 g$ is bounded in $L^2(\mu) \otimes L^2(\mu)$, uniformly in $(x, y, \mu)$, and all these first and second derivatives are Hölder continuous in $y$ uniformly in $(x, \mu)$ and jointly continuous (Assumption (A4) of the source), with $\sigma\sigma^\top$ uniformly elliptic, and satisfying the centering condition $\int_{\mathbb{T}^d} f(x, y, \mu)\,\pi(dy; x, \mu) = 0$ against the unique invariant measure $\pi(\cdot; x, \mu)$ of the frozen fast generator $\mathcal{L}_{x, \mu} = f\cdot\nabla_y + \frac{1}{2}\sigma\sigma^\top : \nabla_y^2$, with periodic cell corrector $\mathcal{L}_{x, \mu} \Phi(x, y, \mu) = -f(x, y, \mu)$ normalized by $\int_{\mathbb{T}^d} \Phi(x, y, \mu)\,\pi(dy; x, \mu) = 0$.

Assume also that the homogenized diffusion covariance $\bar{D}(x, \mu) := \int_{\mathbb{T}^d} (I_d + \nabla_y \Phi)\sigma\sigma^\top (I_d + \nabla_y \Phi)^\top\,\pi(dy; x, \mu)$ is uniformly positive definite, with square root $\bar{\sigma}$ satisfying $\bar{\sigma}\bar{\sigma}^\top = \bar{D}$.

**Theorem (Homogenized McKean–Vlasov law of large numbers).** Viewing the empirical measure $\mu^N := \frac{1}{N}\sum_{i=1}^N \delta_{X^{i,N}} \in \mathcal{P}(C([0, 1], \mathbb{R}^d))$ on path space, as $N \to \infty$ and $\varepsilon(N) \downarrow 0$ simultaneously the law $\mathcal{L}(\mu^N)$ converges weakly in $\mathcal{P}(\mathcal{P}(C([0, 1], \mathbb{R}^d)))$ to the Dirac mass $\delta_{\mu^*}$ at the deterministic path law $\mu^* \in \mathcal{P}(C([0, 1], \mathbb{R}^d))$ whose time marginals satisfy $\mu^* \circ \mathrm{ev}_t^{-1} = \mathcal{L}(\bar{X}_t)$ ($t \in [0, 1]$) for a solution $\bar{X}$ of the homogenized McKean–Vlasov equation

$$
d\bar{X}_t = \bar{\gamma}(\bar{X}_t, \mathcal{L}(\bar{X}_t))\, dt + \bar{\sigma}(\bar{X}_t, \mathcal{L}(\bar{X}_t))\, dW_t, \qquad \mathcal{L}(\bar{X}_0) = \nu_0,
$$

whose effective drift is $\bar{\gamma}(x, \mu) := \int_{\mathbb{T}^d} \bigl[(I_d + \nabla_y \Phi)\, b + \nabla_x \Phi\, f + \sigma\sigma^\top : \nabla_x \nabla_y \Phi\bigr](x, y, \mu)\, \pi(dy; x, \mu)$, with $\Phi$ normalized by $\int_{\mathbb{T}^d} \Phi\, d\pi = 0$, and whose covariance matrix is $\bar{D} = \bar{\sigma}\bar{\sigma}^\top$ as above.

## Depends on

- [Two-scale locally periodic small-noise diffusion and interaction regimes](two-scale-small-noise-diffusion-and-scaling-regimes.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)

## Proof depends on

- [Two-scale locally periodic small-noise diffusion and interaction regimes](two-scale-small-noise-diffusion-and-scaling-regimes.md)
- [Strong solutions of SDEs with Lipschitz coefficients](../../../stochastic-calculus/sde-lipschitz-exists-unique.md)

## Sources

- Z. W. Bezemek and K. Spiliopoulos, *Large deviations for interacting multiscale particle systems*, Stochastic Process. Appl. 155 (2023), 27–108, Section 2 (Equations (6)–(8)) and Theorem 3.1, [Elsevier](https://doi.org/10.1016/j.spa.2022.09.010), [NSF PAR](https://par.nsf.gov/servlets/purl/10404915).
