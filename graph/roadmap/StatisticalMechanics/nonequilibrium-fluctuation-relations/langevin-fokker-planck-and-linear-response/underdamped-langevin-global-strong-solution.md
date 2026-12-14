# Global strong solution for the underdamped Langevin SDE

Let $d\geq 1$, let $M,\Gamma\in\mathbb{R}^{d\times d}$ be symmetric positive-definite matrices, and let $V:\mathbb{R}^d\to\mathbb{R}$ be continuously differentiable with globally Lipschitz gradient. Let $W$ be a standard $d$-dimensional Brownian motion, and let $(Q_0,P_0)$ be square-integrable and independent of $W$. Then the underdamped Langevin equation

$$
dQ_t=M^{-1}P_t\,dt,
\qquad
dP_t=-\nabla V(Q_t)\,dt-\Gamma M^{-1}P_t\,dt+(2\Gamma)^{1/2}\,dW_t
$$

has a unique global strong solution in $\mathbb{R}^d\times\mathbb{R}^d$. Its backward generator on smooth test functions is

$$
\mathcal{L}f
=M^{-1}p\mathbin{\cdot}\nabla_q f
-\nabla V(q)\mathbin{\cdot}\nabla_p f
-\Gamma M^{-1}p\mathbin{\cdot}\nabla_p f
+\Gamma:\nabla^2_{pp}f.
$$

## Depends on

- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Global strong solutions of multidimensional Itô SDEs with Lipschitz coefficients](../../../Probability/stochastic-calculus/stochastic-differential-equations/multidimensional-ito-sde-global-strong-solution-lipschitz.md)

## Sources

- A. B. Duncan, N. Nüsken and G. A. Pavliotis, *Using Perturbed Underdamped Langevin Dynamics to Efficiently Sample from Probability Distributions*, Journal of Statistical Physics 169 (2017), 1098–1131, [doi:10.1007/s10955-017-1906-8](https://doi.org/10.1007/s10955-017-1906-8); read in the authors' copy of the published article at <http://wwwf.imperial.ac.uk/~pavl/ABDNNGAP042017.pdf>: equation (4), pp. 1099–1100, and the general generator formula (10), p. 1102.
- G. A. Pavliotis, *Stochastic Processes and Applications: Diffusion Processes, the Fokker–Planck and Langevin Equations*, Texts in Applied Mathematics 60, Springer, 2014, [doi:10.1007/978-1-4939-1323-7](https://doi.org/10.1007/978-1-4939-1323-7); read in the author's November 11, 2015 manuscript at <https://www.ma.imperial.ac.uk/~pavl/PavliotisBook.pdf>: Theorem 3.6, pp. 57–58.
