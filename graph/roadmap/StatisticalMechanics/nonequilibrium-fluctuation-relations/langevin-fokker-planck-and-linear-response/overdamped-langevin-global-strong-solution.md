# Global strong solution for the overdamped Langevin SDE

Let $d\geq 1$ and $\beta>0$. Let $V:\mathbb{R}^d\to\mathbb{R}$ be continuously differentiable with globally Lipschitz gradient, let $W$ be a standard $d$-dimensional Brownian motion, and let $X_0$ be square-integrable and independent of $W$. Then the overdamped Langevin (Smoluchowski) equation

$$
dX_t=-\nabla V(X_t)\,dt+\sqrt{2\beta^{-1}}\,dW_t
$$

has a unique global strong solution. Its backward generator on twice continuously differentiable test functions is

$$
\mathcal{L}f=-\nabla V\mathbin{\cdot}\nabla f+\beta^{-1}\Delta f.
$$

## Depends on

- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Global strong solutions of multidimensional Itô SDEs with Lipschitz coefficients](../../../Probability/stochastic-calculus/stochastic-differential-equations/multidimensional-ito-sde-global-strong-solution-lipschitz.md)

## Sources

- G. A. Pavliotis, *Stochastic Processes and Applications: Diffusion Processes, the Fokker–Planck and Langevin Equations*, Texts in Applied Mathematics 60, Springer, 2014, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7); read in the author's November 11, 2015 manuscript at <https://www.ma.imperial.ac.uk/~pavl/PavliotisBook.pdf>: Theorem 3.6, pp. 57–58, and Section 4.5, equations (4.65)–(4.66), p. 96.
