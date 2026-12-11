# Bessel law at the root of truncated critical chaos

Use the star-scale cutoff and the barrier notation $A,\beta,\mathcal F_t,f_t^\beta$ below. For $t>0$, put the rooted probability law $\Theta_t^\beta$ on $A\times\Omega$ with σ-algebra $\mathcal B(A)\otimes\mathcal F_t$, where $\mathcal B(A)$ is the Borel σ-algebra of $A$. For every event $E$ in this product σ-algebra, set

$$
\Theta_t^\beta(E)=\frac{1}{\beta|A|}\int_A\int_\Omega \mathbf 1_E(x,\omega)f_t^\beta(x,\omega)\,\mathbb P(d\omega)\,dx,
$$

where $dx$ is Lebesgue measure on $A$ and $\mathbb P$ is the original field law. Under $\Theta_t^\beta$ the path

$$(\beta+\sqrt{2d}\,s-X_s(x))_{0\le s\le t}$$

has the law of a three-dimensional Bessel process started at $\beta$, restricted to $[0,t]$; equivalently, the norm of standard three-dimensional Brownian motion started at a point of norm $\beta$.

## Depends on

- [Star-scale-invariant Gaussian cutoffs](star-scale-invariant-gaussian-cutoffs.md)
- [Barrier-truncated critical derivative martingale](critical-barrier-truncated-derivative-martingale.md)
- [Multidimensional Brownian motion](../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Real square root](../../../../Analysis/special-functions/elementary-transcendental-functions/real-square-root/sqrt.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Filtrations and stopping times](../../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Girsanov's theorem for bounded progressive drift](../../../stochastic-calculus/it-s-formula/girsanov-change-of-measure-for-bounded-drift.md)
- [Brownian transition density killed at a barrier](../../../stochastic-calculus/strong-markov-property-and-reflection-principle/brownian-bridge-barriers/brownian-density-killed-at-a-barrier.md)

## Expansion

Identify the linear Doob transform of Brownian motion killed at zero with the radial law of three-dimensional Brownian motion started at a nonzero point.

## Sources

- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Critical Gaussian multiplicative chaos: Convergence of the derivative martingale*, Ann. Probab. 42 (2014), 1769–1808, <https://doi.org/10.1214/13-AOP890>; [electronic reprint](https://arxiv.org/abs/1206.1671v3), Appendix A.1, Proposition 14, the rooted law and the conditional law of the path at the root.
- B. Duplantier, R. Rhodes, S. Sheffield, and V. Vargas, *Renormalization of critical Gaussian multiplicative chaos and KPZ relation*, Comm. Math. Phys. 330 (2014), 283–330, <https://doi.org/10.1007/s00220-014-2000-6>; locators in [arXiv:1212.0529v3](https://arxiv.org/abs/1212.0529v3), Appendix B.1, pp. 15–16, the rooted law (27), its product σ-algebra, and (29).
