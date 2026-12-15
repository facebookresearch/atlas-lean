# Quantile formula for conditional laws

Let $\pi$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R^2$ with first marginal $\mu$, let $F_\mu$ be the cumulative [distribution function](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md) of $\mu$, and let $G_\mu$ be its [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md). Fix a [quantile lift](quantile-lift-of-a-transport-plan.md) $\tilde\pi$ and a disintegration $(\tilde\pi_s)_{s\in[0,1]}$. Write $\lambda$ for Lebesgue measure on $[0,1]$.

Define the family $(\pi_x)_{x\in\mathbb R}$ by

$$
\pi_x=
\begin{cases}
\tilde\pi_{F_\mu(x)},&\mu(\{x\})=0,\\[2mm]
\displaystyle\frac{1}{\mu(\{x\})}
\int_{G_\mu^{-1}(\{x\})}\tilde\pi_s\,d\lambda(s),
&\mu(\{x\})>0.
\end{cases}
$$

The measure-valued integral in the atomic case is evaluated on a Borel set $B\subseteq\mathbb R$ as $\int_{G_\mu^{-1}(\{x\})}\tilde\pi_s(B)\,d\lambda(s)$.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Distribution function](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Proof depends on

None.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, proof of Lemma B.2, equation (B.4).
