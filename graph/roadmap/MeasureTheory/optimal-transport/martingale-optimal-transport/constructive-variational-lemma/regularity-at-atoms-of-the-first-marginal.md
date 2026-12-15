# Regularity at atoms of the first marginal

Let $\pi$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R^2$ with first marginal $\mu$, and let $(\pi_t)_{t\in\mathbb R}$ be the family of measures given by the [quantile formula for conditional laws](quantile-formula-for-conditional-laws.md). Fix the associated [set $S$ of regular points](regular-set-from-a-quantile-lift.md).

Let $x\in S$ satisfy $\mu(\{x\})>0$, let $B$ be any rational semiopen interval, and let $N_n=[x-\varepsilon_n,x+\varepsilon_n]$, where $\varepsilon_n>0$ and $\varepsilon_n\downarrow0$. Then

$$
\lim_{n\to\infty}\frac{1}{\mu(N_n)}\int_{N_n}|\pi_t(B)-\pi_x(B)|\,d\mu(t)=0.
$$

## Depends on

- [Quantile formula for conditional laws](quantile-formula-for-conditional-laws.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Continuity of measures from below and from above](../../../measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, proof of Lemma B.2, atomic case.
