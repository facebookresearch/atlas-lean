# Kac's Airy-function Laplace transforms for Brownian area functionals

Applying Feynman–Kac equations with linear potential $V(x) = \beta |x|$ expresses the Laplace transforms of both the Brownian first-passage area $\int_0^{T_0} B_s\,ds$ and the full-line absolute area $\int_0^t |B_s|\,ds$ in terms of the Airy function $\operatorname{Ai}$.

Let $(B_s)_{s \ge 0}$ be a standard real Brownian motion under $\mathbb{P}_x$, and let $T_0 = \inf\{t \ge 0 : B_t = 0\}$. Fix $\beta > 0$.

**First-passage area functional.** For every $x \ge 0$, the bounded $C^2$ solution of the homogeneous boundary-value problem $\frac{1}{2} u''(x) - \beta x u(x) = 0$ on $(0, \infty)$ with $u(0) = 1$ yields the exact Laplace transform

$$
\mathbb{E}_x\!\left[\exp\!\left(-\beta \int_0^{T_0} B_s\,ds\right)\right] = \frac{\operatorname{Ai}\bigl((2\beta)^{1/3} x\bigr)}{\operatorname{Ai}(0)},
$$

where $\operatorname{Ai}(0) = (3^{2/3}\Gamma(2/3))^{-1} > 0$. By Brownian scaling, the law of $x^{-3} \int_0^{T_0} B_s\,ds$ is independent of $x > 0$ with Laplace transform $\operatorname{Ai}((2s)^{1/3}) / \operatorname{Ai}(0)$ for $s > 0$.

**Full-line absolute area resolvent.** For every $\alpha > 0$, the resolvent

$$
w_\alpha(x) = \int_0^{\infty} e^{-\alpha t}\,\mathbb{E}_x\!\left[\exp\!\left(-\beta \int_0^t |B_s|\,ds\right)\right] dt
$$

is the unique bounded $C^2(\mathbb{R})$ even solution of $\frac{1}{2} w_\alpha''(x) - (\alpha + \beta |x|) w_\alpha(x) = -1$, whose value at $x = 0$ is

$$
w_\alpha(0) = \frac{2^{1/3}}{\beta^{2/3}} \cdot \frac{-\int_{\xi}^{\infty} \operatorname{Ai}(u)\,du}{\operatorname{Ai}'(\xi)}, \qquad \xi = \frac{2^{1/3} \alpha}{\beta^{2/3}},
$$

with $\operatorname{Ai}'(\xi) < 0$ for all $\xi > 0$.

## Depends on

- [Kac's resolvent Feynman–Kac formula for Brownian functionals](feynman-kac-for-brownian-additive-functionals.md)
- [Law of the hitting time of a level](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/measure-hitting-le.md)

## Proof depends on

- [Kac's resolvent Feynman–Kac formula for Brownian functionals](feynman-kac-for-brownian-additive-functionals.md)
- [Itô's formula](../../../it-s-formula/ito-formula.md)
- [Law of the hitting time of a level](../../../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/measure-hitting-le.md)

## Sources

- M. Kac, *On the average of a certain Wiener functional and a related limit theorem in calculus of probability*, Bull. Amer. Math. Soc. 52(7) (1946), 620–627, [AMS](https://doi.org/10.1090/S0002-9904-1946-08615-2).
- S. Janson, *Brownian excursion area, Wright's constants in graph enumeration, and other Brownian areas*, Probab. Surv. 4 (2007), 80–145, Section 9, [Project Euclid](https://doi.org/10.1214/07-PS104).
- S. N. Majumdar, *Brownian functionals in physics and computer science*, Curr. Sci. 89(12) (2005), 2076–2092, Section 3, [JSTOR](https://www.jstor.org/stable/24111270).
