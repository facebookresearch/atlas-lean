# Total variation between white-noise laws with the same noise level

Two Gaussian white-noise laws with the same constant noise level $\varepsilon$ and mean functions $\mu$, $\nu$ are at total-variation norm $2\bigl(1 - 2\Phi(-D/2)\bigr)$, where $D = \|\mu - \nu\|_{L^2}/\varepsilon$.

Let $\varepsilon > 0$, let $\mu, \nu \in L^2([0, 1])$, and let $P_{\mu, \varepsilon}$ and $P_{\nu, \varepsilon}$ be the laws on $C([0, 1])$ of the white-noise processes

$$
Y_t = \int_0^t \mu(s)\,ds + \varepsilon W_t \quad \text{and} \quad Y_t = \int_0^t \nu(s)\,ds + \varepsilon W_t \qquad (t \in [0, 1]),
$$

where $(W_t)_{t \in [0, 1]}$ is a standard Brownian motion. Let

$$
D^2 = \int_0^1 \frac{(\mu(t) - \nu(t))^2}{\varepsilon^2}\,dt.
$$

Then

$$
\|P_{\mu, \varepsilon} - P_{\nu, \varepsilon}\|_1 = 2\bigl(1 - 2\Phi(-D/2)\bigr),
$$

where $\|P - Q\|_1 = |P - Q|(C([0, 1]))$ is the total-variation norm and $\Phi$ is the standard normal distribution function.

The page assumes that the variance function is constant, equal to $\varepsilon^2$.

## Depends on

- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Total variation distance between finite measures](../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Total variation norm is twice the supremum over events](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)
- [Standard normal CDF](../../../central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)

## Proof depends on

- [Gaussian shift and white noise limit experiments](gaussian-shift-limit-experiment.md)
- [Wiener integrals of deterministic integrands are Gaussian](../../../stochastic-calculus/it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md)
- [Exact total-variation distance between shifted real Gaussians](../../minimax-lower-bounds/comparison-of-statistical-experiments/gaussian-location-comparison-capstone/gaussian-location-total-variation-identity.md)

## Expansion

One step of the proof has no page: the total-variation norm of two mutually absolutely continuous laws equals the total-variation norm of the laws, under each of them, of their log-likelihood ratio. A good expansion adds a settled page for that step. Leads: the three pages under `## Proof depends on`.

## Sources

- L. D. Brown and M. G. Low, "Asymptotic equivalence of nonparametric regression and white noise", *Annals of Statistics* 24(6) (1996), 2384–2398, Section 2, (2.1) and (2.2), p. 2387, [DOI:10.1214/aos/1032181159](https://doi.org/10.1214/aos/1032181159).
