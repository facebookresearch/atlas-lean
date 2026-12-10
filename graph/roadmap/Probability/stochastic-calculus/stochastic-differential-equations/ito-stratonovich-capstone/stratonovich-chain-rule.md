# Stratonovich chain rule for $C^3$ functions of continuous semimartingales

If $X = (X^1, \dots, X^d)$ is a $d$-dimensional continuous semimartingale and $f \in C^3(\mathbb{R}^d, \mathbb{R})$, then $f(X_t)$ satisfies the first-order classical chain rule under Fisk–Stratonovich integration.

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ satisfy the usual conditions, let $X = (X^1, \dots, X^d)$ be a $d$-dimensional continuous semimartingale, and let $f \in C^3(\mathbb{R}^d, \mathbb{R})$. Then for each $1 \le i \le d$, the process $\partial_i f(X)$ is again a continuous semimartingale (by Itô's formula applied to $\partial_i f \in C^2$), its Fisk–Stratonovich integral against $X^i$ is well-defined, and almost surely for all $t \ge 0$,

$$
f(X_t) - f(X_0) = \sum_{i=1}^d \int_0^t \partial_i f(X_s) \circ dX_s^i.
$$

The $C^3$ hypothesis (rather than $C^2$) identifies the quadratic covariation

$$
\langle \partial_i f(X), X^i \rangle_t = \sum_{j=1}^d \int_0^t \partial_{ij} f(X_s)\, d\langle X^j, X^i \rangle_s,
$$

which cancels the second-order Itô correction term.

## Depends on

- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Fisk–Stratonovich integral of continuous semimartingales](stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on

- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)
- [Fisk–Stratonovich integral of continuous semimartingales](stratonovich-integral-for-continuous-semimartingales.md)

## Sources

- P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Stochastic Modelling and Applied Probability 21, Springer (2005), [Springer](https://link.springer.com/book/10.1007/978-3-662-10061-5), Chapter II, Section 7, Theorem 30 (Stratonovich change-of-variables formula for $C^3$ functions).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.3, Exercise 3.3.17.
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, Section 4.6, Proposition 4.8 and the chain rule that follows it (for Itô processes).
