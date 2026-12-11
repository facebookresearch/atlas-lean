# Feynman–Kac representation for linear parabolic PDEs

A classical polynomial-growth $C^{1,2}$ solution $u$ on $[0, T) \times \mathbb{R}^d$ (continuous up to $T$) to the backward Kolmogorov–Schrödinger PDE with potential $V$ and source $f$ is represented as a discounted diffusion expectation.

Fix $T > 0$, $d \ge 1$ and $m \ge 1$, and let $B$ be an $m$-dimensional Brownian motion. Let $b : [0, T] \times \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : [0, T] \times \mathbb{R}^d \to \mathbb{R}^{d \times m}$ be continuous and globally Lipschitz in $x$ with linear growth uniformly in $t$, and set $a = \sigma \sigma^\top$. Let $V : [0, T] \times \mathbb{R}^d \to \mathbb{R}$ be continuous and bounded below ($V \ge -C_V$), and let $f : [0, T] \times \mathbb{R}^d \to \mathbb{R}$ and $g : \mathbb{R}^d \to \mathbb{R}$ be continuous with polynomial growth in $x$. Suppose $u \in C^{1,2}([0, T) \times \mathbb{R}^d)$ extending continuously to $[0, T] \times \mathbb{R}^d$ has polynomial growth in $x$ uniformly on $[0, T]$ and solves the terminal-value problem

$$
\partial_t u + b \cdot \nabla u + \frac{1}{2}\operatorname{tr}(a D^2 u) - V u + f = 0 \quad \text{on } [0, T) \times \mathbb{R}^d, \qquad u(T, x) = g(x).
$$

For any $(t, x) \in [0, T] \times \mathbb{R}^d$, let $(X_s^{t,x})_{t \le s \le T}$ be the unique strong solution to $dX_s = b(s, X_s)\, ds + \sigma(s, X_s)\, dB_s$ with $X_t^{t,x} = x$. Then

$$
u(t, x) = \mathbb{E}\left[g(X_T^{t,x}) e^{-\int_t^T V(r, X_r^{t,x})\,dr} + \int_t^T f(s, X_s^{t,x}) e^{-\int_t^s V(r, X_r^{t,x})\,dr}\, ds\right].
$$

In particular, classical polynomial-growth solutions of the terminal-value problem are unique.

## Depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Proof depends on

- [Strong solutions of SDEs with Lipschitz coefficients](../../sde-lipschitz-exists-unique.md)
- [Multidimensional Itô formula and covariation](../../it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Optional stopping theorem in continuous time](../../../martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Burkholder–Davis–Gundy inequalities for continuous local martingales](../continuous-semimartingales-bdg-and-girsanov/burkholder-davis-gundy-inequality.md)

## Sources

- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 5, Section 5.7, Theorem 5.7.6.
