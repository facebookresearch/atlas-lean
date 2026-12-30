# Standard normalized Brownian excursion

The standard normalized Brownian excursion $e = (e(t))_{t \in [0, 1]}$ is the continuous positive process obtained by conditioning Itô's positive Brownian excursion measure to have unit lifetime, equivalently a three-dimensional Bessel bridge from $0$ to $0$ on $[0, 1]$.

Let $U$ denote the space of continuous excursions from $0$ with finite positive lifetime $\zeta(\omega) = \inf\{t > 0 : \omega(t) = 0\} \in (0, \infty)$, and let $n_+$ denote the restriction of Itô's Brownian excursion measure $n$ (under the Revuz–Yor semimartingale local-time normalization, where $n(\zeta \in d\ell) = (2\pi \ell^3)^{-1/2}\,d\ell$ and $n_+(\zeta \in d\ell) = (2\sqrt{2\pi \ell^3})^{-1}\,d\ell$) to strictly positive excursions. Disintegrating $n_+$ with respect to $\zeta$ yields a unique weakly continuous family of probability measures $(n_+^{(\ell)})_{\ell > 0}$ on $C([0, \infty))$, each supported on paths with $\omega(0) = \omega(\ell) = 0$ and $\omega(t) > 0$ for all $t \in (0, \ell)$.

The **standard normalized Brownian excursion** $e = (e(t))_{t \in [0, 1]}$ is a random element of $C([0, 1])$ distributed according to $n_+^{(1)}$. It is an inhomogeneous Markov process on $(0, 1)$ with one-dimensional marginal densities

$$
f_{e(t)}(x) = \sqrt{\frac{2}{\pi\,t^3 (1 - t)^3}}\,x^2 \exp\!\left(-\frac{x^2}{2 t(1 - t)}\right) \qquad (x > 0,\ 0 < t < 1),
$$

and transition densities (for $0 < s < t < 1$ and $x, y > 0$)

$$
p_{s, t}^{\mathrm{ex}}(x, y) = \frac{p_{t - s}^+(x, y)\,q_{1 - t}(y)}{q_{1 - s}(x)},
$$

where the Brownian transition density killed at $0$ and the first-passage density are

$$
p_u^+(x, y) = \frac{1}{\sqrt{2\pi u}}\Bigl(e^{-(y - x)^2 / (2u)} - e^{-(y + x)^2 / (2u)}\Bigr), \qquad q_u(z) = \frac{z}{\sqrt{2\pi u^3}}\,e^{-z^2 / (2u)}.
$$

## Depends on

- [Itô's theorem on the Poisson point process of Brownian excursions](../../brownian-local-time-and-excursions/ito-excursion-theorem-poisson-point-process.md)
- [Brownian transition density killed at a barrier](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-density-killed-at-a-barrier.md)

## Proof depends on

- [Itô's theorem on the Poisson point process of Brownian excursions](../../brownian-local-time-and-excursions/ito-excursion-theorem-poisson-point-process.md)
- [Williams's characterisation of Itô's Brownian excursion measure](../../brownian-local-time-and-excursions/williams-characterisation-of-the-brownian-excursion-law.md)
- [Brownian transition density killed at a barrier](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-density-killed-at-a-barrier.md)

## Sources

- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), Chapter XII, Section 4 (pp. 495–502), [Springer](https://doi.org/10.1007/978-3-662-06400-9).
- K. L. Chung, *Excursions in Brownian motion*, Ark. Mat. 14 (1976), 155–177, [Project Euclid](https://doi.org/10.1007/BF02385832).
- S. Janson, *Brownian excursion area, Wright's constants in graph enumeration, and other Brownian areas*, Probab. Surv. 4 (2007), 80–145, Section 2, [Project Euclid](https://doi.org/10.1214/07-PS104).
