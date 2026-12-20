# The Walsh stochastic integral against space-time white noise

Predictable square-integrable random fields can be integrated against space-time white noise, giving continuous square-integrable martingales with the Walsh isometry.

Let $\xi$ be Gaussian space-time white noise on $[0, \infty) \times \mathbb{R}$ adapted to a filtration $(\mathcal{F}_t)$. For any predictable random field $H : [0, T] \times \mathbb{R} \times \Omega \to \mathbb{R}$ satisfying $\mathbb{E}[\int_0^T \int_{\mathbb{R}} H(s, y)^2\, dy\, ds] < \infty$, the **Walsh stochastic integral** $M_t = \int_0^t \int_{\mathbb{R}} H(s, y)\, \xi(ds, dy)$ is the unique $L^2$-extension from elementary predictable fields, forming a continuous square-integrable $(\mathcal{F}_t)$-martingale satisfying the **Walsh isometry**

$$
\mathbb{E}\left[\left(\int_0^t \int_{\mathbb{R}} H(s, y)\, \xi(ds, dy)\right)^2\right] = \mathbb{E}\left[\int_0^t \int_{\mathbb{R}} H(s, y)^2\, dy\, ds\right].
$$

## Depends on

- [Space-time white noise](space-time-white-noise-and-walsh-integral.md)

## Proof depends on

- [Space-time white noise](space-time-white-noise-and-walsh-integral.md)
- [Existence of Brownian motion](../../stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Itô integral as an element of $L^2$](../../stochastic-calculus/it-integral/ito-integral-l2.md)

## Sources

- J. B. Walsh, *An introduction to stochastic partial differential equations*, in *École d'Été de Probabilités de Saint-Flour XIV—1984*, Lecture Notes in Math. 1180, Springer (1986), 265–439, [Springer](https://doi.org/10.1007/BFb0074920), Chapter 2, Theorem 2.5 (pp. 291–302).
- D. Khoshnevisan, *Analysis of Stochastic Partial Differential Equations*, CBMS Regional Conference Series in Mathematics 119, American Mathematical Society (2014), [AMS](https://doi.org/10.1090/cbms/119), Chapter 3, Section 3.2.
