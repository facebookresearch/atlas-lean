# Convergence of the critical derivative martingale and Seneta–Heyde scaling at $\gamma_c = \sqrt{2d}$

At the critical parameter $\gamma_c = \sqrt{2d}$ ($\gamma_c = 2$ for the 2D GFF), the derivative martingale $D_\varepsilon$ converges to a nontrivial non-atomic positive random Radon measure $M'$ with full support, and the Seneta–Heyde approximation $\sqrt{\log(1/\varepsilon)}\,M_{\sqrt{2d},\varepsilon}$ converges in probability to $\sqrt{2/\pi}\,M'$.

Let $d \ge 1$, let $D \subset \mathbb{R}^d$ be a bounded open domain, and let $h$ be either (a) a star-scale-invariant (or exact-scale-invariant) log-correlated Gaussian field on $D$ with white-noise cutoff approximations $h_\varepsilon$, or (b) in $d = 2$, the continuum zero-boundary Gaussian free field on a bounded planar domain $D$ with circle-average or smooth compactly supported mollifier regularizations $h_\varepsilon$. Let $D_\varepsilon$ and $\widetilde{M}_\varepsilon = \sqrt{\log(1/\varepsilon)}\,M_{\sqrt{2d}, \varepsilon}$ be the derivative martingale and Seneta–Heyde approximations at $\gamma_c = \sqrt{2d}$.

1. **Derivative martingale convergence:** As $\varepsilon \downarrow 0$, $D_\varepsilon$ converges in probability (and almost surely along white-noise cutoffs or dyadic sequences) in the weak topology of Radon measures on $D$ to a nontrivial, almost surely strictly positive, non-atomic random Radon measure $M'$ on $D$ assigning positive mass to every nonempty open subset of $D$.

2. **Seneta–Heyde scaling and universality:** As $\varepsilon \downarrow 0$, the nonnegative Seneta–Heyde measures converge in probability in the weak topology of Radon measures to an explicit universal constant multiple of $M'$:

$$
\sqrt{\log(1/\varepsilon)}\, M_{\sqrt{2d}, \varepsilon} \xrightarrow{\mathbb{P}} \sqrt{\frac{2}{\pi}}\, M'.
$$

Moreover, the limit $M'$ is independent of the choice of regularization in the stated class, has finite moments $\mathbb{E}[M'(K)^q] < \infty$ for every $q \in (0, 1)$ and compact $K \subset D$, and satisfies $\mathbb{E}[M'(U)] = \infty$ for every nonempty open $U \subseteq D$.

## Expansion

Break this critical GMC existence and universality theorem into intermediate results:

1. **Positivity via barrier-truncated derivative martingales:** Introduce an upper barrier $\beta > 0$ on $\sqrt{2d}\,\operatorname{Var}(h_\varepsilon(x)) - h_\varepsilon(x) + \beta > 0$ so that the truncated approximations form a uniformly integrable nonnegative martingale under the rooted measure.
2. **Convergence and non-degeneracy of the truncated limit:** Use the spine decomposition (Girsanov tilting under which the radial field is a Brownian motion conditioned to stay positive, i.e. a 3-dimensional Bessel process) to show that the truncated limit is nontrivial and stabilizes as $\beta \to \infty$.
3. **Seneta–Heyde equivalence:** Compare the survival probability $\mathbb{P}(\inf_{s \le t} B_s > -\beta) \sim \sqrt{2/(\pi t)}\,\beta$ of a Brownian motion above $-\beta$ with the derivative martingale weight to extract the exact $\sqrt{2/\pi}$ ratio.
4. **Regularization universality and subcritical-limit consistency:** Apply Kahane convexity and the Junnila–Saksman / Powell uniqueness theorems (together with the Aru–Powell–Sepúlveda subcritical limit $(2 - \gamma)^{-1} M_\gamma \to 2 M'$ as $\gamma \uparrow 2$) to establish independence of the regularization.

## Depends on

- [Critical Gaussian multiplicative chaos derivative martingale](critical-gmc-derivative-martingale.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Proof depends on

- [Critical Gaussian multiplicative chaos derivative martingale](critical-gmc-derivative-martingale.md)
- [Kahane's convexity inequality for Gaussian multiplicative chaos](kahane-convexity-inequality.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md)

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Critical Gaussian multiplicative chaos: Convergence of the derivative martingale*, Ann. Probab. 42 (2014), 1769–1808, [Project Euclid](https://doi.org/10.1214/13-AOP890), Theorems 4, 5, and 6.
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, [Springer](https://doi.org/10.1007/s00220-014-2000-6), Theorem 4 and Theorem 5.
- J. Junnila and E. Saksman, *Uniqueness of critical Gaussian chaos*, Electron. J. Probab. 22 (2017), no. 11, 1–31, [Project Euclid](https://doi.org/10.1214/17-EJP33), Theorem 1.1.
- E. Powell, *Critical Gaussian chaos: convergence and uniqueness in the derivative normalisation*, Electron. J. Probab. 23 (2018), no. 31, 1–26, [Project Euclid](https://doi.org/10.1214/18-EJP153), Theorem 1.1.
