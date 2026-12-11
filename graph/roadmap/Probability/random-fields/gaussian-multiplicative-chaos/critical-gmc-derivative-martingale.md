# Critical Gaussian multiplicative chaos derivative martingale

At the critical parameter $\gamma_c = \sqrt{2d}$ (equal to $2$ in dimension $d = 2$), differentiating the renormalized exponential measure with respect to $-\gamma$ defines the critical derivative martingale approximations $D_\varepsilon(dx)$ alongside the Seneta–Heyde renormalization $\sqrt{\log(1/\varepsilon)}\,M_{\sqrt{2d},\varepsilon}(dx)$.

Let $d \ge 1$, let $D \subset \mathbb{R}^d$ be a bounded open domain, and let $h$ be a log-correlated Gaussian field on $D$ with regularizations $h_\varepsilon$ ($\varepsilon > 0$) satisfying $\operatorname{Var}(h_\varepsilon(x)) = \log(1/\varepsilon) + O(1)$ on compact subsets of $D$. Set the critical parameter $\gamma_c := \sqrt{2d}$ (so $\gamma_c = 2$ for the 2D Gaussian free field), and write $M_{\gamma, \varepsilon}(dx) := \exp(\gamma h_\varepsilon(x) - \frac{\gamma^2}{2}\operatorname{Var}(h_\varepsilon(x)))\,dx$.

1. **Derivative martingale approximation:** Differentiating $M_{\gamma, \varepsilon}(dx)$ with respect to $-\gamma$ at $\gamma = \gamma_c = \sqrt{2d}$ defines the signed random measure

$$
D_\varepsilon(dx) := -\left.\frac{\partial}{\partial \gamma}\right|_{\gamma = \sqrt{2d}} M_{\gamma, \varepsilon}(dx) = \Bigl(\sqrt{2d}\,\operatorname{Var}\bigl(h_\varepsilon(x)\bigr) - h_\varepsilon(x)\Bigr)\exp\!\left(\sqrt{2d}\, h_\varepsilon(x) - d\operatorname{Var}\bigl(h_\varepsilon(x)\bigr)\right) dx.
$$

For white-noise (star-scale-invariant) decompositions where $(h_\varepsilon)_{\varepsilon > 0}$ has independent increments in $\varepsilon$ with respect to a common scale filtration $\mathcal{F}_\varepsilon$, the process $\varepsilon \mapsto D_\varepsilon(A)$ is a signed martingale.

2. **Seneta–Heyde approximation:** The companion nonnegative rescaled approximation is defined by

$$
\widetilde{M}_{\varepsilon}(dx) := \sqrt{\log(1/\varepsilon)}\, M_{\sqrt{2d}, \varepsilon}(dx) = \sqrt{\log(1/\varepsilon)}\, \exp\!\left(\sqrt{2d}\, h_\varepsilon(x) - d\operatorname{Var}\bigl(h_\varepsilon(x)\bigr)\right) dx.
$$

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Proof depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Critical Gaussian multiplicative chaos: Convergence of the derivative martingale*, Ann. Probab. 42 (2014), 1769–1808, [Project Euclid](https://doi.org/10.1214/13-AOP890), Sections 1–2.
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, [Springer](https://doi.org/10.1007/s00220-014-2000-6), Section 1.
