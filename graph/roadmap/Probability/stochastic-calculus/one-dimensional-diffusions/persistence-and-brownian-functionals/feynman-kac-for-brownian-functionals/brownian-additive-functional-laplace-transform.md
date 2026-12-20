# Additive functionals of Brownian motion and their exponential resolvents

For a nonnegative measurable potential $V : \mathbb{R} \to [0, \infty)$, the Brownian additive functional $A_t = \int_0^t V(B_s)\,ds$ is studied through its damped semigroup $u(x, t)$ and its time-Laplace resolvent $w_\alpha(x)$.

Let $(B_t)_{t \ge 0}$ be a standard real Brownian motion started at $x \in \mathbb{R}$ under $\mathbb{P}_x$, and let $V : \mathbb{R} \to [0, \infty)$ be a locally bounded Borel-measurable potential. The **Brownian additive functional** associated with $V$ is the nondecreasing continuous process

$$
A_t = \int_0^t V(B_s)\,ds \qquad (t \ge 0).
$$

For any bounded Borel-measurable terminal function $f : \mathbb{R} \to \mathbb{R}$, the **Feynman–Kac semigroup** is

$$
u(x, t) = \mathbb{E}_x\!\left[f(B_t)\,\exp\!\left(-\int_0^t V(B_s)\,ds\right)\right] \qquad (x \in \mathbb{R},\ t \ge 0),
$$

and for every $\alpha > 0$, the associated **Feynman–Kac resolvent** is the absolutely convergent Laplace transform

$$
w_\alpha(x) = \int_0^{\infty} e^{-\alpha t} u(x, t)\,dt = \mathbb{E}_x\!\left[\int_0^{\infty} e^{-\alpha t - \int_0^t V(B_s)\,ds} f(B_t)\,dt\right].
$$

When $V \ge 0$ and $\|f\|_\infty < \infty$, $|u(x, t)| \le \|f\|_\infty$ and $|w_\alpha(x)| \le \|f\|_\infty / \alpha$ for all $x \in \mathbb{R}$ and $\alpha > 0$.

## Depends on

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Sources

- M. Kac, *On distributions of certain Wiener functionals*, Trans. Amer. Math. Soc. 65(1) (1949), 1–13, [AMS](https://doi.org/10.1090/S0002-9947-1949-0027960-X).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), Chapter 4, Section 4.4, [Springer](https://doi.org/10.1007/978-1-4612-0949-2).
- S. N. Majumdar, *Brownian functionals in physics and computer science*, Curr. Sci. 89(12) (2005), 2076–2092, [JSTOR](https://www.jstor.org/stable/24111270).
