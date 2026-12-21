# Stationary probability measure of a linear stochastic differential equation

Let $A$ be a real $n \times n$ matrix and $B$ a real $n \times m$ matrix. A probability measure $\nu$ on $\mathbb R^n$ is a *stationary*, or *invariant*, probability measure of the linear stochastic differential equation

$$dx(t) = A x(t)\, dt + B\, dw(t)$$

if the following holds for every probability space, every standard $m$-dimensional [Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md) $w$ on it, every random vector $x_0$ on it with law $\nu$ that is [independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md) of $w$, and every [solution](solution-of-a-linear-stochastic-differential-equation.md) $x$ of the equation with initial value $x_0$: for every $t > 0$ the random vector $x(t)$ has law $\nu$.

The page assumes that the condition of the sources, which they state for a single process, is meant for every such probability space, Brownian motion, initial vector and solution.

## Depends on

- [Solution of a linear stochastic differential equation](solution-of-a-linear-stochastic-differential-equation.md)
- [Multidimensional Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- M. Zakai and J. Snyders, "Stationary probability measures for linear differential equations driven by white noise", *Journal of Differential Equations* 8 (1970), 27–33, <https://doi.org/10.1016/0022-0396(70)90037-9>, Section 1, equation (1) and the paragraph after it, p. 27: writing $P_0$ for the law of the initial value $x_0$ and $P_t$ for the law of $x(t)$, a probability measure is stationary (invariant) for the solution of (1) when $P_t = P_0$ for every $t > 0$.
- G. A. Pavliotis, *Stochastic Processes and Applications: Diffusion Processes, the Fokker–Planck and Langevin Equations*, Texts in Applied Mathematics 60, Springer, 2014, read in the author's copy of 11 November 2015, <https://www.ma.imperial.ac.uk/~pavl/PavliotisBook.pdf>, Section 2.3, equation (2.32), p. 36, and Section 2.4, equation (2.36), p. 37 of that copy: for a Markov process in $\mathbb R^d$ whose initial value has law $\mu$, the law at time $t$ is the image $P_t^*\mu$ of $\mu$ under the adjoint of the transition semigroup, and an invariant measure is a probability measure $\mu$ with $P_t^*\mu = \mu$, a law that the time evolution of the process leaves unchanged.
