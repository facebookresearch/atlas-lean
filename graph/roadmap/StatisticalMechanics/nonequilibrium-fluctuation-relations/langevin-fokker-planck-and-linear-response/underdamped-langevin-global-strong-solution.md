# Global strong solution for the underdamped Langevin SDE

Let $d\geq 1$, let $M,\Gamma\in\mathbb{R}^{d\times d}$ be symmetric positive-definite matrices, and let $V:\mathbb{R}^d\to\mathbb{R}$ be smooth with globally Lipschitz gradient. On a complete filtered probability space satisfying the usual conditions, let $W$ be a standard $d$-dimensional Brownian motion and let $(Q_0,P_0)$ be square-integrable and $\mathcal{F}_0$-measurable. Then the underdamped Langevin equation

$$
dQ_t=M^{-1}P_t\,dt,
\qquad
dP_t=-\nabla V(Q_t)\,dt-\Gamma M^{-1}P_t\,dt+(2\Gamma)^{1/2}\,dW_t
$$

has a unique global strong solution in $\mathbb{R}^d\times\mathbb{R}^d$. On $C_c^2(\mathbb{R}^{2d})$, its backward generator is

$$
\mathcal{L}f
=M^{-1}p\mathbin{\cdot}\nabla_q f
-\nabla V(q)\mathbin{\cdot}\nabla_p f
-\Gamma M^{-1}p\mathbin{\cdot}\nabla_p f
+\Gamma:\nabla^2_{pp}f,
$$

where $\Gamma:\nabla^2_{pp}f=\operatorname{tr}(\Gamma^{\mathsf T}\nabla^2_{pp}f)$ is the Frobenius contraction.

## Depends on

- [Multidimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Itô integral process](../../../Probability/stochastic-calculus/it-integral/ito-integral-2.md)

## Proof depends on

- [Global strong solutions of multidimensional Itô SDEs under local monotonicity and coercivity](../../../Probability/stochastic-calculus/stochastic-differential-equations/multidimensional-ito-sde-global-strong-solution-local-monotonicity.md)
- [Multidimensional Itô formula with covariation](../../../Probability/stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- A. B. Duncan, N. Nüsken and G. A. Pavliotis, *Using Perturbed Underdamped Langevin Dynamics to Efficiently Sample from Probability Distributions*, Journal of Statistical Physics 169 (2017), 1098–1131, [doi:10.1007/s10955-017-1906-8](https://doi.org/10.1007/s10955-017-1906-8); read in the authors' copy of the published article at <http://wwwf.imperial.ac.uk/~pavl/ABDNNGAP042017.pdf>: equation (4), p. 1099, and the general generator formula (10), p. 1102.
- C. Prévôt and M. Röckner, *A Concise Course on Stochastic Partial Differential Equations*, Lecture Notes in Mathematics 1905, Springer, 2007, [doi:10.1007/978-3-540-70781-3](https://doi.org/10.1007/978-3-540-70781-3): Chapter 3, Theorem 3.1.1 and its proof in Section 3.2, pp. 44–53. Global Lipschitz continuity of $\nabla V$ makes the phase-space drift satisfy its local-monotonicity and coercivity hypotheses.
