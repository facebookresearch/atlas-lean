# Regular set from a quantile lift

Let $\pi$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R^2$ with first marginal $\mu$, let $G_\mu$ be the [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of $\mu$, and let $D$ be its [exceptional set of quantile parameters](exceptional-parameters-of-the-quantile-function.md).

Fix a [quantile lift](quantile-lift-of-a-transport-plan.md) $\tilde\pi$ and a disintegration $(\tilde\pi_s)_{s\in[0,1]}$. Fix a set $R\subseteq(0,1)$ of full Lebesgue measure such that for every $s \in R$, every rational semiopen interval $B$ and all sequences $a_n, b_n \to s$ with $a_n \le s < b_n$ or $a_n < s \le b_n$, $\frac{1}{b_n - a_n} \int_{a_n}^{b_n} |\tilde\pi_t(B) - \tilde\pi_s(B)|\,dt \to 0$, where a *rational semiopen interval* is an interval $]q, q']$ or $]-\infty, q']$ with $q, q' \in \mathbb Q \cup \{\pm\infty\}$ (Beiglböck and Juillet, 2016, Appendix B.1, (36)–(38)).

The set of regular points associated with these choices is

$$
S=G_\mu(R\setminus D)\subseteq\mathbb R.
$$

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Exceptional parameters of the quantile function](exceptional-parameters-of-the-quantile-function.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the interior regular points preceding Lemma B.1 and the construction before Lemma B.2.
