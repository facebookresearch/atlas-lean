# Louchard–Takács Laplace transform of the Airy distribution

The Laplace transform of the Brownian excursion area $\mathcal{A} = \int_0^1 e(t)\,dt$ admits an exact spectral expansion over the negative zeros of the Airy function $\operatorname{Ai}$, and its double Laplace transform over excursion lifetimes equals a logarithmic derivative of $\operatorname{Ai}$.

Let $\mathcal{A} = \int_0^1 e(t)\,dt$ be the standard Brownian excursion area, and let $0 > a_1 > a_2 > \dots$ denote the strictly negative simple zeros of the Airy function $\operatorname{Ai}(z)$ (with $|a_1| \approx 2.338107$).

**Spectral Laplace transform.** For every complex $s$ with $\operatorname{Re}(s) > 0$,

$$
\mathbb{E}\bigl[e^{-s \mathcal{A}}\bigr] = \sqrt{2\pi}\,s \sum_{k=1}^{\infty} \exp\!\left(-|a_k|\,2^{-1/3} s^{2/3}\right),
$$

where $s^{2/3}$ denotes the principal branch on $\{\operatorname{Re}(s) > 0\}$ and the series converges absolutely because $|a_k| \sim (3\pi k / 2)^{2/3}$.

**Double Laplace transform in lifetime and area.** Integrating against the full Itô excursion lifetime density $n(\zeta \in dt) = (2\pi t^3)^{-1/2}\,dt$ (under the Revuz–Yor normalization) yields, for every $\lambda > 0$ and $\beta > 0$,

$$
\int_0^{\infty} \frac{e^{-\lambda t}}{\sqrt{2\pi t^3}}\left(1 - \mathbb{E}\bigl[e^{-\beta t^{3/2} \mathcal{A}}\bigr]\right) dt = -(2\beta)^{1/3} \frac{\operatorname{Ai}'\bigl(2^{1/3} \lambda \beta^{-2/3}\bigr)}{\operatorname{Ai}\bigl(2^{1/3} \lambda \beta^{-2/3}\bigr)} - \sqrt{2\lambda}.
$$

## Depends on

- [Airy distribution of the Brownian excursion area](airy-distribution-of-brownian-excursion-area.md)
- [Kac's resolvent Feynman–Kac formula for Brownian functionals](../feynman-kac-for-brownian-functionals/feynman-kac-for-brownian-additive-functionals.md)

## Proof depends on

- [Airy distribution of the Brownian excursion area](airy-distribution-of-brownian-excursion-area.md)
- [Kac's resolvent Feynman–Kac formula for Brownian functionals](../feynman-kac-for-brownian-functionals/feynman-kac-for-brownian-additive-functionals.md)
- [Itô's theorem on the Poisson point process of Brownian excursions](../../brownian-local-time-and-excursions/ito-excursion-theorem-poisson-point-process.md)

## Sources

- G. Louchard, *Kac's formula, Lévy's local time and Brownian excursion*, J. Appl. Probab. 21(3) (1984), 479–499, [Cambridge Core](https://doi.org/10.2307/3213611).
- L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23(3) (1991), 557–585, Section 3, [Cambridge Core](https://doi.org/10.2307/1427622).
- S. Janson, *Brownian excursion area, Wright's constants in graph enumeration, and other Brownian areas*, Probab. Surv. 4 (2007), 80–145, Section 13, equations (80) and (81), and Appendix C.4, [Project Euclid](https://doi.org/10.1214/07-PS104).
