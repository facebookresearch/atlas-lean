# Global strong solution for the overdamped Langevin SDE

Let $d\geq 1$ and $\beta>0$. On a complete filtered probability space satisfying the usual conditions, let $W$ be a standard $d$-dimensional Brownian motion and let $X_0$ be a square-integrable $\mathcal{F}_0$-measurable random variable. Let $V\in C^2(\mathbb{R}^d)$. Suppose that for some $K\geq 0$ and every $x\in\mathbb{R}^d$,

$$
-2x\mathbin{\cdot}\nabla V(x)+2d\beta^{-1}\leq K(1+|x|^2).
$$

Then the overdamped Langevin (Smoluchowski) equation

$$
dX_t=-\nabla V(X_t)\,dt+\sqrt{2\beta^{-1}}\,dW_t
$$

has a unique global strong solution. On $C_c^2(\mathbb{R}^d)$, its backward generator is

$$
\mathcal{L}f=-\nabla V\mathbin{\cdot}\nabla f+\beta^{-1}\Delta f.
$$

## Depends on

- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô integral process](../../../Probability/stochastic-calculus/it-integral/ito-integral-2.md)

## Proof depends on

- [Global strong solutions of multidimensional Itô SDEs under local monotonicity and coercivity](../../../Probability/stochastic-calculus/stochastic-differential-equations/multidimensional-ito-sde-global-strong-solution-local-monotonicity.md)
- [Multidimensional Itô formula with covariation](../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- G. A. Pavliotis, *Stochastic Processes and Applications: Diffusion Processes, the Fokker–Planck and Langevin Equations*, Texts in Applied Mathematics 60, Springer, 2014, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7); read in the author's November 11, 2015 manuscript at <https://www.ma.imperial.ac.uk/~pavl/PavliotisBook.pdf>: Section 4.5, equations (4.65)–(4.66), p. 96.
- C. Prévôt and M. Röckner, *A Concise Course on Stochastic Partial Differential Equations*, Lecture Notes in Mathematics 1905, Springer, 2007, [doi:10.1007/978-3-540-70781-3](https://doi.org/10.1007/978-3-540-70781-3): Chapter 3, Theorem 3.1.1 and its proof in Section 3.2, pp. 44–53, applied with $b=-\nabla V$ and constant diffusion matrix $\sqrt{2\beta^{-1}}I$.
