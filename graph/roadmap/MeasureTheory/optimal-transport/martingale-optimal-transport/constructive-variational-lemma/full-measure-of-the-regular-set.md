# Full measure of the regular set

Let $\pi$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R^2$ with first marginal $\mu$, let $G_\mu$ be the [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of $\mu$, and let $D$ be its [exceptional set of quantile parameters](exceptional-parameters-of-the-quantile-function.md). Fix a [quantile lift](quantile-lift-of-a-transport-plan.md) $\tilde\pi$ and its disintegration. Fix a full-Lebesgue-measure set $R\subseteq(0,1)$ such that for every $s \in R$, every rational semiopen interval $B$ and all sequences $a_n, b_n \to s$ with $a_n \le s < b_n$ or $a_n < s \le b_n$, $\frac{1}{b_n - a_n} \int_{a_n}^{b_n} |\tilde\pi_t(B) - \tilde\pi_s(B)|\,dt \to 0$, where a *rational semiopen interval* is an interval $]q, q']$ or $]-\infty, q']$ with $q, q' \in \mathbb Q \cup \{\pm\infty\}$ (Beiglböck and Juillet, 2016, Appendix B.1, (36)–(38)), and put $S=G_\mu(R\setminus D)$.

Then

$$
\mu(S)=1.
$$

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Exceptional parameters of the quantile function](exceptional-parameters-of-the-quantile-function.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Continuity of the quantile function off its exceptional parameters](quantile-representation-and-exceptional-parameters.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)

## Expansion

- Prove that $\mu(S)=1$ (stated without proof in Beiglböck and Juillet, 2016, Appendix B.1, construction before Lemma B.2).

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the construction before Lemma B.2.
