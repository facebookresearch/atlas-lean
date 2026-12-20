# Critical Gaussian multiplicative chaos and the derivative martingale

In dimension $d = 1$ at the critical coupling $\gamma_c = \sqrt{2}$, the **derivative martingale** $D_\varepsilon(dx)$ and the **Seneta–Heyde measure** $\sqrt{\log(1/\varepsilon)}\, M_{\sqrt{2}, \varepsilon}(dx)$ provide the renormalized approximations to one-dimensional critical Gaussian multiplicative chaos.

Let $D \subset \mathbb{R}$ be a bounded open interval (or the unit circle $S^1$), and let $h$ be a centered 1D log-correlated Gaussian field on $D$ with unit-coefficient covariance kernel $K(x, y) = \log|x - y|^{-1} + g(x, y)$ ($g$ continuous and bounded on compact subsets) and regularizations $(h_\varepsilon)_{\varepsilon \in (0, 1)}$ satisfying $\operatorname{Var}(h_\varepsilon(x)) = \log(1/\varepsilon) + O(1)$. Set the **1D critical parameter** $\gamma_c := \sqrt{2}$.

1. **Critical standard approximation:** The unrescaled exponential measure

    $$
    M_{\sqrt{2}, \varepsilon}(dx) := \exp\!\left(\sqrt{2}\, h_\varepsilon(x) - \operatorname{Var}\bigl(h_\varepsilon(x)\bigr)\right) dx
    $$

    converges weakly in probability to $0$ as $\varepsilon \downarrow 0$.

2. **Derivative martingale approximation:** Taking minus the $\gamma$-derivative of $M_{\gamma, \varepsilon}(dx)$ at $\gamma = \sqrt{2}$ defines the signed **derivative martingale measures**

    $$
    D_\varepsilon(dx) := \Bigl(\sqrt{2}\, \operatorname{Var}\bigl(h_\varepsilon(x)\bigr) - h_\varepsilon(x)\Bigr) \exp\!\left(\sqrt{2}\, h_\varepsilon(x) - \operatorname{Var}\bigl(h_\varepsilon(x)\bigr)\right) dx.
    $$

3. **Seneta–Heyde approximation:** Rescaling the vanishing critical measure by $\sqrt{\log(1/\varepsilon)}$ defines the positive **Seneta–Heyde approximating measures**

    $$
    \widetilde{M}_{\varepsilon}(dx) := \sqrt{\log(1/\varepsilon)}\, M_{\sqrt{2}, \varepsilon}(dx), \qquad 0 < \varepsilon < 1.
    $$

## Depends on

- [Log-correlated Gaussian field](../../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../../../../random-fields/gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [Degeneracy of Gaussian multiplicative chaos for $\gamma > \sqrt{2d}$](../../../../random-fields/gaussian-multiplicative-chaos/gmc-degeneracy-for-supercritical-gamma.md)

## Proof depends on

- [Log-correlated Gaussian field](../../../../random-fields/gaussian-multiplicative-chaos/log-correlated-gaussian-field.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](../../../../random-fields/gaussian-multiplicative-chaos/kahane-gaussian-multiplicative-chaos-existence.md)
- [Degeneracy of Gaussian multiplicative chaos for $\gamma > \sqrt{2d}$](../../../../random-fields/gaussian-multiplicative-chaos/gmc-degeneracy-for-supercritical-gamma.md)

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Critical Gaussian multiplicative chaos: Convergence of the derivative martingale*, Ann. Probab. 42 (2014), no. 5, 1769–1808, [DOI](https://doi.org/10.1214/13-AOP890), Section 2 and Section 4.
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), no. 1, 283–330, [DOI](https://doi.org/10.1007/s00220-014-2000-6), Section 1.
