# Fisk–Stratonovich integral of continuous semimartingales

The Fisk–Stratonovich integral of a continuous semimartingale $X$ against $Y$ is defined as their Itô stochastic integral plus half their quadratic covariation $\frac{1}{2}\langle X, Y \rangle_t$.

Let $(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbb{P})$ be a filtered probability space satisfying the usual conditions, and let $X = X_0 + M + A$ and $Y = Y_0 + N + C$ be continuous semimartingales, where $M, N$ are continuous local martingales vanishing at $0$ and $A, C$ are continuous adapted processes of finite variation on compact intervals vanishing at $0$. Let $\langle X, Y \rangle_t = \langle M, N \rangle_t$ denote their quadratic covariation. The **Fisk–Stratonovich stochastic integral** of $X$ with respect to $Y$ is the continuous semimartingale defined for all $t \ge 0$ by

$$
\int_0^t X_s \circ dY_s := \int_0^t X_s\, dY_s + \frac{1}{2}\langle X, Y \rangle_t,
$$

where $\int_0^t X_s\, dY_s = \int_0^t X_s\, dN_s + \int_0^t X_s\, dC_s$ is the Itô semimartingale integral. Along partitions $\pi_n = (t_k^n)_{k \ge 0}$ of $[0, \infty)$ whose mesh on each compact interval tends to $0$, the trapezoidal sums

$$
\sum_{k \ge 0} \frac{X_{t_k \wedge t} + X_{t_{k+1} \wedge t}}{2}\, (Y_{t_{k+1} \wedge t} - Y_{t_k \wedge t})
$$

converge to $\int_0^t X_s \circ dY_s$ uniformly in $t$ on compacts, in probability.

## Depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)

## Proof depends on

- [Local martingales and localization](../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)
- [Quadratic variation of continuous local martingales](../../../martingales/quadratic-variation-of-continuous-local-martingales/quadratic-variation-process-m-for-continuous-loc.md)
- [Stochastic integral against a continuous local martingale](../../it-integral/stochastic-integral-against-continuous-local-mar.md)
- [Itô's formula for continuous semimartingales with bounded derivatives](../../it-s-formula/ito-formula-for-continuous-semimartingales-bound.md)

## Sources

- P. E. Protter, *Stochastic Integration and Differential Equations*, 2nd ed., Stochastic Modelling and Applied Probability 21, Springer (2005), [Springer](https://link.springer.com/book/10.1007/978-3-662-10061-5), Chapter II, Section 7 (Stratonovich integral, pp. 82–84).
- I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, 2nd ed., Graduate Texts in Mathematics 113, Springer (1991), [Springer](https://link.springer.com/book/10.1007/978-1-4612-0949-2), Chapter 3, Section 3.3, Equation (3.14).
- D. Nualart, *Malliavin Calculus and Normal Approximations*, lecture notes, University of Kansas, <http://web.archive.org/web/20250909115259/https://nualart.ku.edu/Course.pdf>, Section 4.6, Proposition 4.8 and the chain rule that follows it (for Itô processes).
