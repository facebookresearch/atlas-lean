# Kac's resolvent Feynman–Kac formula for Brownian functionals

For a nonnegative piecewise-continuous potential $V$, the time-Laplace transform $w_\alpha(x)$ of $\mathbb{E}_x[f(B_t) e^{-\int_0^t V(B_s)\,ds}]$ is the unique bounded $C^1$ solution of the ordinary differential equation $\frac{1}{2} w_\alpha'' - (\alpha + V) w_\alpha = -f$.

Let $V : \mathbb{R} \to [0, \infty)$ be piecewise continuous with at most finitely many jump discontinuities (and locally bounded), let $f : \mathbb{R} \to \mathbb{R}$ be bounded and piecewise continuous with the same regularity, and fix $\alpha > 0$.

**Full-line resolvent ODE.** The Feynman–Kac resolvent

$$
w_\alpha(x) = \mathbb{E}_x\!\left[\int_0^{\infty} e^{-\alpha t - \int_0^t V(B_s)\,ds} f(B_t)\,dt\right]
$$

is the unique bounded function $w \in C^1(\mathbb{R})$ that is $C^2$ off the discontinuity set of $V$ and $f$ and satisfies

$$
\frac{1}{2} w''(x) - \bigl(\alpha + V(x)\bigr) w(x) = -f(x)
$$

at every continuity point $x$ of $V$ and $f$.

**Half-line killed resolvent ODE.** On $(0, \infty)$ with absorbing boundary at $0$ and hitting time $T_0 = \inf\{t \ge 0 : B_t = 0\}$, the killed resolvent

$$
w_\alpha^+(x) = \mathbb{E}_x\!\left[\int_0^{T_0} e^{-\alpha t - \int_0^t V(B_s)\,ds} f(B_t)\,dt\right] \qquad (x \ge 0)
$$

is the unique bounded solution in $C([0, \infty)) \cap C^1((0, \infty))$ (and $C^2$ off discontinuities) of the same ODE with Dirichlet boundary condition $w_\alpha^+(0) = 0$.

## Depends on

- [Brownian additive functional](../../../markov-properties-and-paths-of-brownian-motion/brownian-exponential-resolvent/brownian-additive-functional.md)
- [Damped Brownian expectation](../../../markov-properties-and-paths-of-brownian-motion/brownian-exponential-resolvent/brownian-damped-expectation.md)
- [Exponential resolvent of a Brownian additive functional](../../../markov-properties-and-paths-of-brownian-motion/brownian-exponential-resolvent/brownian-exponential-resolvent.md)
- [Existence of Brownian motion](../../../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)

## Proof depends on

- [Time-Laplace representation of the Brownian resolvent](../../../markov-properties-and-paths-of-brownian-motion/brownian-exponential-resolvent/exponential-resolvent-eq-integral.md)
- [Itô's formula](../../../it-s-formula/ito-formula.md)
- [Optional stopping for submartingales at a bounded stopping time](../../../../martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Sources

- M. Kac, *On distributions of certain Wiener functionals*, Trans. Amer. Math. Soc. 65(1) (1949), 1–13, Theorem 1, [AMS](https://doi.org/10.1090/S0002-9947-1949-0027960-X).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Springer (1991), Chapter 4, Section 4.4, [Springer](https://doi.org/10.1007/978-1-4612-0949-2).
- D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999), Chapter VIII, Section 3, [Springer](https://doi.org/10.1007/978-3-662-06400-9).
