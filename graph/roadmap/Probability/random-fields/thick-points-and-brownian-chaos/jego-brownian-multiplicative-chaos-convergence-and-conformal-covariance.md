# Convergence, thick-point factorization, and conformal covariance of Brownian multiplicative chaos

For every $\gamma \in (0, 2)$, Jego's approximating Brownian multiplicative chaos measures converge in probability to a nontrivial non-atomic random measure $\mu^\gamma$ supported on planar Brownian thick points, satisfying exact exponential thick-point factorization and conformal covariance of exponent $2 + \gamma^2/2$.

Let $D \subset \mathbb{R}^2$ be a bounded open simply connected planar domain with starting point $x_0 \in D$, conformal radius $R(x, D)$, and Dirichlet Green's function $G_D(x_0, x)$ (normalized for standard planar Brownian motion), and fix $\gamma \in (0, 2)$. Let $\mu_\varepsilon^\gamma$ and $\nu_\varepsilon^\gamma$ be Jego's approximating Brownian multiplicative chaos and flat thick-point measures for planar Brownian motion killed upon exiting $D$.

1. **Vague convergence throughout the subcritical phase:** As $\varepsilon \downarrow 0$, $\mu_\varepsilon^\gamma$ and $\nu_\varepsilon^\gamma$ converge in probability (with respect to the vague topology on $D$ and $D \times (\mathbb{R} \cup \{+\infty\})$ respectively) to nontrivial, non-atomic random Borel measures $\mu^\gamma$ and $\nu^\gamma$.

2. **Product factorization, first moment, and thick-point volume limit:** Almost surely under $\mathbb{P}_{x_0}$, $\nu^\gamma$ factorizes as

$$
\nu^\gamma(dx, dt) = (2\pi)^{-1/2}\, \mu^\gamma(dx)\, e^{-\gamma t}\, dt,
$$

and for every Borel set $A \subseteq D$,

$$
\mathbb{E}_{x_0}\!\left[\mu^\gamma(A)\right] = \sqrt{2\pi}\,\gamma \int_A R(x, D)^{\gamma^2/2}\, G_D(x_0, x)\, dx \in [0, \infty),
$$

which is strictly positive when $A$ has positive Lebesgue measure.

In particular, for the $\varepsilon$-thick point set $\mathcal{T}_\varepsilon^\gamma := \{x \in D : L_{x,\varepsilon}(\tau) \ge \gamma^2 \varepsilon (\log\varepsilon)^2\}$, the rescaled Lebesgue measure converges in $L^1$:

$$
\lim_{\varepsilon \downarrow 0} |\log\varepsilon|\,\varepsilon^{-\gamma^2/2}\, \operatorname{Leb}\bigl(\mathcal{T}_\varepsilon^\gamma\bigr) = \frac{1}{\sqrt{2\pi}\,\gamma}\, \mu^\gamma(D).
$$

3. **Conformal covariance:** For every conformal bijection $\varphi : D \to D'$, writing $\mu_{D', \varphi(x_0)}^\gamma$ for the Brownian multiplicative chaos measure of planar Brownian motion started at $\varphi(x_0)$ and killed on exiting $D'$, we have the distributional identity

$$
\mu_{D', \varphi(x_0)}^\gamma\bigl(\varphi(A)\bigr) \stackrel{d}{=} \int_A \bigl|\varphi'(x)\bigr|^{2 + \gamma^2/2}\, \mu_{D, x_0}^\gamma(dx) \qquad \text{for all Borel } A \subseteq D.
$$

## Expansion

Break this Brownian multiplicative chaos theorem into intermediate results:

1. **Joint continuity of circle local times:** Construct a jointly continuous modification of $(x, \varepsilon) \mapsto L_{x,\varepsilon}(\tau)$ via Besov/Kolmogorov continuity bounds for radial Brownian local times.
2. **Good-event truncation (Berestycki-style barrier method):** Introduce multiscale upper barriers on $\sqrt{\varepsilon^{-1} L_{x,\varepsilon}(\tau)}$ so that the truncated measures are uniformly bounded in $L^2$ across the entire subcritical range $\gamma \in (0, 2)$, not merely the $L^2$ regime $\gamma < \sqrt{2}$.
3. **Cauchy property in $L^2$ on good events:** Evaluate two-point excursion correlations of circle local times for separated pairs $x, y \in D$ to prove $L^2$-Cauchy convergence of truncated approximations as $\varepsilon \downarrow 0$.
4. **Conformal covariance and axiomatic characterization:** Deduce conformal covariance from conformal invariance of planar Brownian motion and the scaling of circle radii under $|\varphi'(x)|$, and establish uniqueness via the Markovian excursion decomposition.

## Depends on

- [Jego's Brownian multiplicative chaos approximations](jego-brownian-multiplicative-chaos-measure.md)
- [Hausdorff dimension and maximum of planar Brownian thick points](planar-brownian-occupation-thick-point-spectrum.md)

## Proof depends on

- [Jego's Brownian multiplicative chaos approximations](jego-brownian-multiplicative-chaos-measure.md)
- [Hausdorff dimension and maximum of planar Brownian thick points](planar-brownian-occupation-thick-point-spectrum.md)

## Sources

- A. Jego, *Planar Brownian motion and Gaussian multiplicative chaos*, Ann. Probab. 48 (2020), 1597–1643, [Project Euclid](https://doi.org/10.1214/19-AOP1399), Theorem 1.1, Theorem 1.2, Corollary 1.1, (1.3), and Corollary 1.4(iv).
- A. Jego, *Characterisation of planar Brownian multiplicative chaos*, Comm. Math. Phys. 399 (2023), 971–1019, [Springer](https://doi.org/10.1007/s00220-022-04570-z), Theorem 1.1.
