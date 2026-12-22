# Importance sampling estimator and asymptotic optimality for rare events

An importance sampling scheme for a small-noise rare-event expectation $\theta(\varepsilon) = \mathbb{E}[\exp(-g(X^\varepsilon_T)/\varepsilon)]$ is asymptotically optimal if its second moment decays at twice the large-deviation rate of $\theta(\varepsilon)$.

Let $(X^\varepsilon_t)_{t \in [0, T]}$ solve $dX^\varepsilon_t = b(X^\varepsilon_t)\,dt + \sqrt{\varepsilon}\,\sigma(X^\varepsilon_t)\,dW_t$ under $\mathbb{P}$, and let $g : \mathbb{R}^d \to [0, \infty]$ be measurable (e.g. $g = 0$ on a rare target set $A$ and $+\infty$ outside $A$) such that $\theta(\varepsilon) := \mathbb{E}[\exp(-g(X^\varepsilon_T)/\varepsilon)]$ satisfies the large-deviation decay

$$
\lim_{\varepsilon \downarrow 0} \bigl(-\varepsilon \log \theta(\varepsilon)\bigr) = \gamma \in (0, \infty).
$$

Given a progressively measurable control $v^\varepsilon$ satisfying Novikov's condition, define the tilted measure $\bar{\mathbb{P}}^\varepsilon$ under which $\bar{W}_t := W_t - \varepsilon^{-1/2}\int_0^t v^\varepsilon_s\,ds$ is a standard Brownian motion, so the sampled process solves $d\bar{X}^\varepsilon_t = \bigl(b(\bar{X}^\varepsilon_t) + \sigma(\bar{X}^\varepsilon_t) v^\varepsilon_t\bigr)\,dt + \sqrt{\varepsilon}\,\sigma(\bar{X}^\varepsilon_t)\,d\bar{W}_t$ with Radon–Nikodym likelihood ratio

$$
\frac{d\mathbb{P}}{d\bar{\mathbb{P}}^\varepsilon} = \exp\!\left(-\frac{1}{\sqrt{\varepsilon}} \int_0^T v^\varepsilon_s \cdot d\bar{W}_s - \frac{1}{2\varepsilon} \int_0^T |v^\varepsilon_s|^2\, ds\right).
$$

The **unbiased importance sampling estimator** is $\hat{\theta}^\varepsilon := \exp(-g(\bar{X}^\varepsilon_T)/\varepsilon) \frac{d\mathbb{P}}{d\bar{\mathbb{P}}^\varepsilon}$ ($\bar{\mathbb{E}}^\varepsilon[\hat{\theta}^\varepsilon] = \theta(\varepsilon)$). By Jensen's inequality, $\bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2] \ge \theta(\varepsilon)^2$, so

$$
\limsup_{\varepsilon \downarrow 0} \bigl(-\varepsilon \log \bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2]\bigr) \le 2\gamma.
$$

The scheme is **asymptotically optimal** (or **asymptotically efficient**) if this upper bound is achieved:

$$
\liminf_{\varepsilon \downarrow 0} \bigl(-\varepsilon \log \bar{\mathbb{E}}^\varepsilon[(\hat{\theta}^\varepsilon)^2]\bigr) \ge 2\gamma,
$$

which ensures the relative error $\sqrt{\operatorname{Var}(\hat{\theta}^\varepsilon)}/\theta(\varepsilon)$ grows subexponentially rather than exponentially in $\varepsilon^{-1}$.

## Depends on

- [Freidlin–Wentzell large deviation principle for small-noise diffusions](../freidlin-wentzell-small-noise-ldp/freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md)

## Proof depends on

- [Freidlin–Wentzell large deviation principle for small-noise diffusions](../freidlin-wentzell-small-noise-ldp/freidlin-wentzell-ldp-for-small-noise-sdes.md)
- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md)

## Sources

- P. Dupuis and H. Wang, *Importance sampling, large deviations, and differential games*, Stoch. Stoch. Rep. 76 (2004), 481–508, Section 2, [Taylor & Francis](https://doi.org/10.1080/10451120410001733845).
- A. Budhiraja and P. Dupuis, *Analysis and Approximation of Rare Events: Representations and Weak Convergence Methods*, Probability Theory and Stochastic Modelling 94, Springer (2019), Chapter 14, Sections 14.1–14.2, [Springer](https://doi.org/10.1007/978-1-4939-9579-0).
- P. Dupuis, K. Spiliopoulos, and H. Wang, *Importance sampling for multiscale diffusions*, Multiscale Model. Simul. 10 (2012), 1–27, Sections 2.1 and 2.3, [SIAM](https://doi.org/10.1137/110842545), [arXiv:1107.5448v1](https://arxiv.org/abs/1107.5448v1).
- P. Glasserman and Y. Wang, *Counterexamples in importance sampling for large deviations probabilities*, Ann. Appl. Probab. 7 (1997), 731–746, Section 2, Equations (4)–(5), [Project Euclid](https://doi.org/10.1214/aoap/1034801251).
