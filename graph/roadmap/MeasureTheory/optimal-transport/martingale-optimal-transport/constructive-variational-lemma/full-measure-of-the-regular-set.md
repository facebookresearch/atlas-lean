# Full measure of the regular set

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$, let $G_\mu$ be the quantile function of $\mu$, and let $D$ be its exceptional set of quantile parameters. Fix a quantile lift $\tilde\pi$ and its disintegration. Fix a full-Lebesgue-measure set $R\subseteq(0,1)$ given by Lemma B.1 for that disintegration, and put $S=G_\mu(R\setminus D)$.

Then

$$
\mu(S)=1.
$$

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Exceptional parameters of the quantile function](exceptional-parameters-of-the-quantile-function.md)
- [Quantile lift of a transport plan](quantile-lift-of-a-transport-plan.md)
- [Regular set from a quantile lift](regular-set-from-a-quantile-lift.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)

## Proof depends on

- [Quantile representation and exceptional parameters](quantile-representation-and-exceptional-parameters.md)
- [Lebesgue points of kernels on the unit interval](lebesgue-points-of-kernels-on-the-unit-interval.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)
- The source's assertion, in the construction before Lemma B.2, that $S$ has full measure.

## Expansion

The source asserts that $S$ has full measure without proof. A proof needs: $\lambda(R\setminus D)=1$, since $\lambda(R)=1$ and $D$ is countable; the measurability of $S=G_\mu(R\setminus D)$; and $\mu(S)=\lambda(G_\mu^-1(S))\geq\lambda(R\setminus D)$, by the pushforward $\mu=(G_\mu)_\#\lambda_{[0,1]}$.

## Remarks

The source's claims beyond the statement above.

> Note that $S$ has full measure and that it may depend on the disintegration of $\tilde\pi$.

— Beiglböck and Juillet, Appendix B.1, the construction before Lemma B.2.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the construction before Lemma B.2.
