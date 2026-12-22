# Large deviation principle for weakly interacting multiscale particle systems

In the joint limit $N \to \infty$ and $\varepsilon(N) \downarrow 0$, the empirical measure process $\mu^N$ of locally periodic weakly interacting multiscale diffusions satisfies a large deviation principle at speed $N$ with both variational and Dawson–Gärtner negative-Sobolev rate functions.

Let $\mu^N := \frac{1}{N}\sum_{i=1}^N \delta_{X^{i,N}} \in \mathcal{P}(C([0, 1], \mathbb{R}^d))$ be the path-space empirical measure of the $N$-particle locally periodic weakly interacting multiscale diffusion started at deterministic positions with $\mu^N_0 \to \nu_0$ in $\mathcal{P}_2(\mathbb{R}^d)$ and $\varepsilon(N) \downarrow 0$ as $N \to \infty$, under Assumptions (A1)–(A6) (uniform ellipticity, centering, $W_2$-Lipschitz and Lions-differentiability regularity, and uniform positive-definiteness of $\bar{D} = \bar{\sigma}\bar{\sigma}^\top$). For the full LDP (matching the Laplace upper bound to the lower bound), assume in addition either:

- **(B2):** the fast drift and diffusion coefficients do not depend on the slow position ($f = f(y, \mu)$ and $\sigma = \sigma(y, \mu)$); or
- **(B1) and (C1):** $f \equiv 0$, $\sigma = \sigma(x, \mu)$, $d = m$, weak-sense uniqueness holds for the controlled McKean–Vlasov equation, and the strengthened initial convergence hypothesis holds.

**Theorem (Bezemek–Spiliopoulos multiscale interacting-particle LDP).** As $N \to \infty$ and $\varepsilon(N) \downarrow 0$:

1. *(Path-space variational LDP, Theorem 3.7.)* The empirical measures $(\mu^N)_{N \ge 1}$ satisfy the large deviation principle in $\mathcal{P}(C([0, 1], \mathbb{R}^d))$ at speed $N$ with good rate function

$$
I_{\mathrm{path}}(\theta) := \inf_{\Theta \in \mathcal{V} : \Theta_X = \theta} \frac{1}{2} \int_{C([0, 1], \mathbb{R}^d) \times \mathcal{M}_1(\mathbb{T}^d \times \mathbb{R}^m)} \left(\int_{\mathbb{T}^d \times \mathbb{R}^m \times [0, 1]} |z|^2\, q(dy\,dz\,dt)\right) \Theta_{X, \rho}(d\phi\,dq),
$$

where $\mathcal{V}$ is the set of laws $\Theta$ of triples $(\bar{X}, \rho, W)$ on $C([0, 1], \mathbb{R}^d) \times \mathcal{M}_1(\mathbb{T}^d \times \mathbb{R}^m) \times C([0, 1], \mathbb{R}^d)$ such that $W$ is a standard $d$-dimensional Brownian motion and $\bar{X}$ is a weak solution of the controlled McKean–Vlasov equation $d\bar{X}_t = \bigl[\bar{\gamma}(\bar{X}_t, \mathcal{L}(\bar{X}_t)) + \int_{\mathbb{T}^d \times \mathbb{R}^m} (I_d + \nabla_y \Phi)\,\sigma(\bar{X}_t, y, \mathcal{L}(\bar{X}_t))\,z\,\rho_t(dy\,dz)\bigr]\,dt + \bar{\sigma}(\bar{X}_t, \mathcal{L}(\bar{X}_t))\,dW_t$, with $\mathbb{E}^\Theta \int |z|^2\,\rho(dy\,dz\,dt) < \infty$, $\mathcal{L}(\bar{X}_0) = \nu_0$, and $\rho(dy\,dz\,dt) = \gamma_t(dz; y)\,\pi(dy; \bar{X}_t, \mathcal{L}(\bar{X}_t))\,dt$ $\Theta$-almost surely for a measurable kernel $\gamma$; $\Theta_X$ is the law of $\bar{X}$ and $\Theta_{X, \rho}$ the law of $(\bar{X}, \rho)$ (Bezemek–Spiliopoulos, Definition 3.2 and Equation (15));
2. *(Marginal-flow contraction and Dawson–Gärtner negative-Sobolev form, Section 5.2 and Theorem 3.8.)* Contracting to the time-marginal flow $\mu = (\mu_t)_{t \in [0, 1]} \in C([0, 1], \mathcal{P}(\mathbb{R}^d))$ yields the explicit non-variational Dawson–Gärtner action functional

$$
I(\mu) = \frac{1}{2} \int_0^1 \sup_{\varphi \in C^\infty_c(\mathbb{R}^d) : \langle |\bar{\sigma}^\top \nabla\varphi|^2, \mu_t \rangle \neq 0} \frac{\bigl|\langle \varphi, \dot{\mu}_t - \bar{\mathcal{L}}(\mu_t)^* \mu_t \rangle\bigr|^2}{\bigl\langle |\bar{\sigma}(\cdot, \mu_t)^\top \nabla\varphi|^2, \mu_t \bigr\rangle}\, dt
$$

for flows $\mu$ that are absolutely continuous in the sense of distributions (Definition 5.10 of the source) with $\mu_0 = \nu_0$, and $I(\mu) = +\infty$ for every other $\mu$ (Theorem 3.8).

## Depends on

- [Weakly interacting multiscale particle system and homogenized McKean–Vlasov limit](weakly-interacting-multiscale-particle-system-and-mckean-vlasov-limit.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](dupuis-spiliopoulos-multiscale-ldp.md)

## Proof depends on

- [Weakly interacting multiscale particle system and homogenized McKean–Vlasov limit](weakly-interacting-multiscale-particle-system-and-mckean-vlasov-limit.md)
- [Dupuis–Spiliopoulos large deviation principle for multiscale diffusions](dupuis-spiliopoulos-multiscale-ldp.md)

## Expansion

- Prove that for a complete inner product space $E$ over $\mathbb R$ or $\mathbb C$, the map sending $y\in E$ to the functional $u\mapsto\langle y,u\rangle$ is a conjugate-linear isometric bijection from $E$ onto its continuous dual (The mathlib Community, 2026, `InnerProductSpace.toDual`).

Decompose the Bezemek–Spiliopoulos interacting-particle LDP into four sub-problems:
1. **Controlled $N$-particle empirical-occupation tightness:** apply the Boué–Dupuis representation to the $N$ independent Brownian motions $W^1, \dots, W^N$ with a single control $u^{i,N} \in \mathbb{R}^m$ per particle and prove tightness of the empirical occupation measures $Q^N$ using Poisson-equation regularity in $(x, y, \mu)$ (Section 6).
2. **Laplace lower bound and level-set compactness:** identify every limit point of controlled empirical measures as solving the controlled homogenized Fokker–Planck equation with invariant fast marginal $\pi(dy; x, \mu_t)$, and establish compactness of sublevel sets $\{I \le M\}$ (Sections 7–8).
3. **Laplace upper bound via feedback McKean–Vlasov controls:** approximate any finite-rate flow $\mu$ by smooth feedback controls and prove convergence of the controlled interacting particles to $\mu$ (Section 9).
4. **Equivalence with the Dawson–Gärtner negative-Sobolev functional:** prove Theorem 3.8 via Hilbert-space Riesz representation in the weighted Sobolev space $H^{-1}_{\bar{D}}(\mu_t)$ (Section 5.2).

## Sources

- Z. W. Bezemek and K. Spiliopoulos, *Large deviations for interacting multiscale particle systems*, Stochastic Process. Appl. 155 (2023), 27–108, Theorem 3.7, Theorem 3.8, and Section 5.2, [Elsevier](https://doi.org/10.1016/j.spa.2022.09.010), [NSF PAR](https://par.nsf.gov/servlets/purl/10404915).
- D. A. Dawson and J. Gärtner, *Large deviations from the McKean–Vlasov limit for weakly interacting diffusions*, Stochastics 20 (1987), 247–308, Theorem 5.1, [Taylor & Francis](https://doi.org/10.1080/17442508708833446).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Mathlib/Analysis/InnerProductSpace/Dual.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Dual.lean): `InnerProductSpace.toDual`.
