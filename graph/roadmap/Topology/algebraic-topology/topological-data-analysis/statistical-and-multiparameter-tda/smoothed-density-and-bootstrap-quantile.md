# Smoothed density and its bootstrap quantile

For a Borel probability law $P$ on $\mathbb R^D$, a fixed bandwidth $h>0$ and a radial density kernel with profile $K$, define the smoothed density

$$p_h(x)=\int h^{-D} K(\|x-u\|_2/h)\,dP(u).$$

Given independent $X_1,\ldots,X_n$ of law $P$, let $\widehat p_h$ use the empirical law in place of $P$. Let $\widehat p_h^*$ use the empirical law of $n$ conditionally independent draws from that empirical law. For $0<\alpha<1$ the conditional upper-tail quantile on a compact domain $X$ is

$$Z_\alpha=\inf\left\{t:\Pr\left(\sqrt{nh^D}\,\|\widehat p_h^*-\widehat p_h\|_{\infty,X}>t\mid X_1,\ldots,X_n\right)\le\alpha\right\},$$

where $\|g\|_{\infty,X}=\sup_{x\in X}|g(x)|$.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Empirical measure of a sample](../../../../Probability/large-deviations/sanov-s-theorem/sample-empirical-measure.md)
- [Canonical bootstrap coupling](../../../../Probability/statistical-estimation/bootstrap-and-the-mallows-metric/bootstrap-mean-clt/bootstrap-measure.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Sources

- B. T. Fasy, F. Lecci, A. Rinaldo, L. Wasserman, S. Balakrishnan, and A. Singh, [*Confidence sets for persistence diagrams*](https://arxiv.org/pdf/1303.7117v3), *The Annals of Statistics* 42 (2014), electronic reprint arXiv:1303.7117v3, §4.4, (26)–(27), p. 15, the density formulas on p. 17, and (37) with the quantile immediately following it, p. 18.
