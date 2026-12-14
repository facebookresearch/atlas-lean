# Quantile lift of a transport plan

Let $\pi$ be a probability measure on $\mathbb R^2$ with first marginal $\mu$, and let $G_\mu$ be the quantile function of $\mu$. Write $\lambda_{[0,1]}$ for Lebesgue measure restricted to $[0,1]$.

Choose random variables $(U,G_\mu(U),Y)$ as in the construction before Lemma B.2: $U$ has law $\lambda_{[0,1]}$, and $(G_\mu(U),Y)$ has law $\pi$. Define the lifted measure $\tilde\pi$ to be the law of $(U,Y)$.

Fix a disintegration $(\tilde\pi_s)_{s\in[0,1]}$ of this lifted measure with respect to $\lambda_{[0,1]}$; $\tilde\pi_s$ is the conditional law of $Y$ given $U=s$.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Measurability of the quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/measurable-cdf-quantile.md)

## Proof depends on

None: the random variables and disintegration are fixed as in the source's defining construction.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix B.1, the construction before Lemma B.2.
