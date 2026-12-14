# Exceptional parameters of the quantile function

Let $\mu$ be a probability measure on $\mathbb R$, let $F_\mu$ be its cumulative distribution function, and let $G_\mu$ be its quantile function on $[0,1]$. Values of $G_\mu$ at the boundary of $[0,1]$ may be infinite, as in Section 1.2 of the source.

Define the exceptional set of quantile parameters by

$$
D=\{s\in[0,1]:F_\mu^{-1}(\{s\})\text{ is a nontrivial interval}\}.
$$

Here $F_\mu^{-1}(\{s\})=\{t\in\mathbb R:F_\mu(t)=s\}$, and a nontrivial interval contains more than one point.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)

## Proof depends on

None: this page gives the definition in Appendix B.1.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.2 (quantile functions and their boundary values); Appendix B.1, the construction before Lemma B.2.
