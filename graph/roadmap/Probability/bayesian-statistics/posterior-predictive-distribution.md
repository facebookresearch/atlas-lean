# The posterior predictive distribution

Let $\pi$ be a prior probability on a standard Borel parameter space $\Theta$, let $P_\theta$ and $Q_\theta$ be Markov kernels from $\Theta$ to standard Borel observation spaces, and let $(\theta, X, Y)$ have the law $\pi(d\theta)P_\theta(dx)Q_\theta(dy)$, so that $X$ and $Y$ are conditionally independent given $\theta$.

Let $\pi(d\theta \mid x)$ be any regular conditional law of $\theta$ given $X=x$. The kernel defined on measurable sets $B$ in the state space of $Y$ by

$$
M_x(B) = \int_\Theta Q_\theta(B)\,\pi(d\theta \mid x)
$$

is a regular conditional law of $Y$ given $X=x$. For each such regular conditional law $R$, the equality $M_x(B)=R_x(B)$ holds for all measurable $B$ simultaneously outside a single null set for the marginal law of $X$. The two versions need not agree on that null set.

## Depends on

- [Probability measure](../foundations/probability-measures/is-probability-measure.md)
- [Markov kernel](../kernels/markov-kernels/a-probability-law-at-every-input.md)
- [Regular conditional distribution (kernel form)](../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)
- [Posterior reconstruction of the joint law](posterior-reconstruction-of-the-joint-law/reversing-the-order-of-a-joint-measure.md)
- [The integral formula for kernel composition](../kernels/the-integral-formula-for-kernel-composition/averaging-a-second-transition-over-the-first.md)
- [Conditional kernels agree off a marginal null set](../kernels/almost-everywhere-uniqueness-of-conditional-kern/conditional-kernels-agree-off-a-marginal-null-se.md)

## Sources

- Mathlib, `MeasureTheory.Measure.parallelComp_comp_compProd` and `ProbabilityTheory.Kernel.parallelComp_comp_prod` for the joint-law form of kernel composition, `ProbabilityTheory.Kernel.comp_apply'` for the mixture integral, and `ProbabilityTheory.eq_condKernel_of_measure_eq_compProd` for uniqueness as measures.
- A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin, *Bayesian Data Analysis*, 3rd ed., CRC Press, 2013, Section 1.3, equation (1.4), for posterior predictive averaging.
