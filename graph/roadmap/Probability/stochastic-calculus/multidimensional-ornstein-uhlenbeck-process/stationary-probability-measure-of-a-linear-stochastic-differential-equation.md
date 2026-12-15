# Stationary probability measure of a linear stochastic differential equation

Let $A$ be a real $n \times n$ matrix and $B$ a real $n \times m$ matrix. A probability measure $\nu$ on $\mathbb R^n$ is a *stationary*, or *invariant*, probability measure of the linear stochastic differential equation

$$dx(t) = A x(t)\, dt + B\, dw(t)$$

if the following holds for every probability space, every standard $m$-dimensional [Brownian motion](../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) $w$ on it, every random vector $x_0$ on it with law $\nu$ that is [independent](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md) of $w$, and every [solution](solution-of-a-linear-stochastic-differential-equation.md) $x$ of the equation with initial value $x_0$: for every $t > 0$ the random vector $x(t)$ has law $\nu$.

The page assumes that the source's condition, stated for the process defined by the equation, is meant for every such probability space, Brownian motion, initial vector and solution.

## Depends on

- [Solution of a linear stochastic differential equation](solution-of-a-linear-stochastic-differential-equation.md)
- [Multidimensional Brownian motion](../construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- M. Zakai and J. Snyders, "Stationary probability measures for linear differential equations driven by white noise", *Journal of Differential Equations* 8 (1970), 27–33, <https://doi.org/10.1016/0022-0396(70)90037-9>, Section 1, equation (1) and the paragraph after it, p. 27: $P_0(dx)$ is the probability measure induced by $x_0$ and $P_t(dx)$ the measure induced by $x(t)$, and stationary (invariant) probability measures for the process defined by (1) are those satisfying $P_0(dx) = P_t(dx)$ for all $t > 0$.
