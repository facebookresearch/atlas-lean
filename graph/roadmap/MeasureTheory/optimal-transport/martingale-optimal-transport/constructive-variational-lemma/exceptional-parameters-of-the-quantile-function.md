# Exceptional parameters of the quantile function

Let $\mu$ be a [probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md) on $\mathbb R$, let $F_\mu$ be its cumulative [distribution function](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md), and let $G_\mu$ be its [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) on $[0,1]$. Here $G_\mu(s)=\inf\{t\in\mathbb R:s\le F_\mu(t)\}$ for every $s\in[0,1]$, with $\inf\emptyset=+\infty$, so $G_\mu(0)=-\infty$; this boundary convention differs from the linked page, which sets the value $0$ outside $(0,1)$.

Define the exceptional set of quantile parameters by

$$
D=\{s\in[0,1]:F_\mu^{-1}(\{s\})\text{ is a nontrivial interval}\}.
$$

Here $F_\mu^{-1}(\{s\})=\{t\in\mathbb R:F_\mu(t)=s\}$, and a nontrivial interval contains more than one point.

## Depends on

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Distribution function](../../../../Probability/convergence-of-measures/helly-s-selection-theorem/is-distribution-function.md)

## Proof depends on

None.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 1.2 (quantile functions and their boundary values); Appendix B.1, the construction before Lemma B.2.
