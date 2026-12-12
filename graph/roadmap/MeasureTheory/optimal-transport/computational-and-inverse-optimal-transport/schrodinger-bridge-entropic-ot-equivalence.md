# Equivalence of the dynamic Schrödinger bridge and entropic optimal transport

By the chain rule for relative entropy, the dynamic Schrödinger bridge equals the static bridge plus zero conditional bridge discrepancy, and for Brownian reference motion with diffusivity $\varepsilon > 0$ it is mathematically identical to quadratic entropic optimal transport at regularization $\varepsilon$.

**Theorem (Léonard, 2014).** Let $E$ be a Polish space, let $R \in \mathcal{P}(C([0, 1]; E))$ be a reference path probability measure with endpoint joint law $R_{01} = (e_0, e_1)_\# R$ and conditional bridge disintegration $R^{xy} := R(\cdot \mid e_0 = x, e_1 = y)$, and let $\mu_0, \mu_1 \in \mathcal{P}(E)$ satisfy $\mathrm{SB}_{\mathrm{stat}}(\mu_0, \mu_1; R_{01}) < \infty$.

1. **Dynamic-to-static equivalence:** The dynamic and static Schrödinger bridge values coincide, $\mathrm{SB}_{\mathrm{dyn}}(\mu_0, \mu_1; R) = \mathrm{SB}_{\mathrm{stat}}(\mu_0, \mu_1; R_{01})$, and the unique dynamic minimizer $P^*$ is reconstructed from the unique static minimizer $\pi^* \in \Pi(\mu_0, \mu_1)$ by pasting the reference bridges:

$$
P^*(\cdot) = \int_{E \times E} R^{xy}(\cdot)\, d\pi^*(x, y).
$$

2. **Identification with quadratic entropic OT:** Let $E = \mathbb{R}^d$, let $R^\varepsilon$ be the law of Brownian motion with diffusivity $\varepsilon > 0$ started from $\mu_0 \in \mathcal{P}_2(\mathbb{R}^d)$ (so $R_{01}^\varepsilon(dx, dy) = \mu_0(dx) (2\pi \varepsilon)^{-d/2} \exp(-|y - x|^2 / (2\varepsilon))\, dy$), and assume $\mu_1 = \rho_1\, dx \in \mathcal{P}_2(\mathbb{R}^d)$ has finite differential entropy $\int_{\mathbb{R}^d} \rho_1(x) |\log \rho_1(x)|\, dx < \infty$. Then for every $\pi \in \Pi(\mu_0, \mu_1)$,

$$
\varepsilon\, D_{\mathrm{KL}}\bigl(\pi \,\|\, R_{01}^\varepsilon\bigr) = \int_{\mathbb{R}^d \times \mathbb{R}^d} \frac{1}{2}|x - y|^2\, d\pi(x, y) + \varepsilon\, D_{\mathrm{KL}}(\pi \,\|\, \mu_0 \otimes \mu_1) + \varepsilon \int_{\mathbb{R}^d} \rho_1(y) \log \rho_1(y)\, dy + \frac{\varepsilon d}{2}\log(2\pi \varepsilon),
$$

so minimizing $D_{\mathrm{KL}}(P \,\|\, R^\varepsilon)$ is equivalent to solving the [entropically regularized optimal transport problem](entropic-optimal-transport-problem.md) for $c(x, y) = \frac{1}{2}|x - y|^2$ with parameter $\varepsilon$.

**Proof.** By the chain rule for KL divergence applied to the disintegration $P = \int P^{xy}\, dP_{01}(x, y)$ versus $R = \int R^{xy}\, dR_{01}(x, y)$,

$$
D_{\mathrm{KL}}(P \,\|\, R) = D_{\mathrm{KL}}(P_{01} \,\|\, R_{01}) + \int_{E \times E} D_{\mathrm{KL}}(P^{xy} \,\|\, R^{xy})\, dP_{01}(x, y) \ge D_{\mathrm{KL}}(P_{01} \,\|\, R_{01}),
$$

with equality iff $P^{xy} = R^{xy}$ for $P_{01}$-a.e. $(x, y)$, establishing (1). For (2), the Radon–Nikodym ratio $\frac{d(\mu_0 \otimes \mu_1)}{dR_{01}^\varepsilon}(x, y) = (2\pi \varepsilon)^{d/2} \exp(|x - y|^2 / (2\varepsilon))\, \rho_1(y)$ splits $\log \frac{d\pi}{dR_{01}^\varepsilon} = \log \frac{d\pi}{d(\mu_0 \otimes \mu_1)} + \frac{1}{2\varepsilon}|x - y|^2 + \log \rho_1(y) + \frac{d}{2}\log(2\pi \varepsilon)$; integrating against $\pi$ and multiplying by $\varepsilon$ yields the identity.

## Depends on

- [Static and dynamic Schrödinger bridge problems](static-and-dynamic-schrodinger-bridge.md)
- [Entropically regularized optimal transport problem](entropic-optimal-transport-problem.md)

## Proof depends on

- [Static and dynamic Schrödinger bridge problems](static-and-dynamic-schrodinger-bridge.md)
- [Entropically regularized optimal transport problem](entropic-optimal-transport-problem.md)
- [Chain rule for relative entropy](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-add.md)

## Sources

- C. Léonard, [*A survey of the Schrödinger problem and some of its connections with optimal transport*](https://doi.org/10.3934/dcds.2014.34.1533), Discrete Contin. Dyn. Syst. 34(4) (2014), 1533–1574: Section 2, Proposition 2.3 and Section 5.
