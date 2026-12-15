# Regular set from a quantile lift

Let $\pi$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R^2$ with first marginal $\mu$, let $G_\mu$ be the [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of $\mu$, and let $D$ be its [exceptional set of quantile parameters](exceptional-parameters-of-the-quantile-function.md).

Fix a [quantile lift](quantile-lift-of-a-transport-plan.md) $\tilde\pi$ and a disintegration $(\tilde\pi_s)_{s\in[0,1]}$. Fix a set $R\subseteq(0,1)$ of full Lebesgue measure given by [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md) for this disintegration.

The set of regular points associated with these choices is

$$
S=G_\mu(R\setminus D)\subseteq\mathbb R.
$$

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Exceptional parameters of the quantile function](exceptional-parameters-of-the-quantile-function.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

None.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the interior regular points preceding Lemma B.1 and the construction before Lemma B.2.
