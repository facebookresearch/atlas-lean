# Density and left/right tail asymptotics of the Airy distribution

The Airy distribution has a $C^{\infty}$ probability density on $(0, \infty)$ given by a confluent hypergeometric series over the zeros of $\operatorname{Ai}$, with a Gaussian right tail $e^{-6x^2}$ and a singular left tail $e^{-2|a_1|^3 / (27 x^2)}$.

Let $\mathcal{A} = \int_0^1 e(t)\,dt$ be the standard Brownian excursion area and let $0 > a_1 > a_2 > \dots$ be the negative zeros of $\operatorname{Ai}$.

**Explicit density.** The random variable $\mathcal{A}$ admits an everywhere positive $C^{\infty}$ probability density $f_{\mathcal{A}}$ on $(0, \infty)$ given by

$$
f_{\mathcal{A}}(x) = \frac{2\sqrt{6}}{x^2} \sum_{k=1}^{\infty} e^{-v_k}\,v_k^{2/3}\,U\!\left(-\frac{5}{6},\ \frac{4}{3};\ v_k\right), \qquad v_k = \frac{2 |a_k|^3}{27 x^2} \quad (x > 0),
$$

where $U(a, b; z)$ is Tricomi's confluent hypergeometric function.

**Left tail as $x \to 0^+$.** Controlled by the first negative Airy zero $|a_1| \approx 2.338107$,

$$
\lim_{x \to 0^+} x^2 \ln \mathbb{P}(\mathcal{A} < x) = -\frac{2 |a_1|^3}{27}.
$$

**Right tail as $x \to +\infty$.** The upper tail decays quadratically in the exponent:

$$
\lim_{x \to +\infty} \frac{\ln \mathbb{P}(\mathcal{A} > x)}{x^2} = -6.
$$

## Depends on

- [Airy distribution of the Brownian excursion area](airy-distribution-of-brownian-excursion-area.md)
- [Louchard–Takács Laplace transform of the Airy distribution](louchard-takacs-laplace-transform-of-airy-distribution.md)

## Proof depends on

- [Louchard–Takács Laplace transform of the Airy distribution](louchard-takacs-laplace-transform-of-airy-distribution.md)
- [Takács moment recursion for the Brownian excursion area](takacs-moment-recursion-for-airy-area.md)

## Sources

- L. Takács, *A Bernoulli excursion and its various applications*, Adv. Appl. Probab. 23(3) (1991), 557–585, Theorem 5, [Cambridge Core](https://doi.org/10.2307/1427622).
- S. Janson, *Brownian excursion area, Wright's constants in graph enumeration, and other Brownian areas*, Probab. Surv. 4 (2007), 80–145, Section 14, equation (92), and Section 15, equations (93)–(97), [Project Euclid](https://doi.org/10.1214/07-PS104).
- S. Janson and G. Louchard, *Tail estimates for the Brownian excursion area and other Brownian areas*, Electron. J. Probab. 12 (2007), 1600–1632, [Project Euclid](https://doi.org/10.1214/EJP.v12-471).
