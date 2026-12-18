# Joint distribution of the quantile coupling

Let $\mu,\nu$ be Borel probability measures on $\mathbb R$. For $\rho=\mu,\nu$ write $F_\rho(x)=\rho((-\infty,x])$ and $G_\rho(u)=\inf\{x\in\mathbb R:F_\rho(x)\ge u\}$ for $0<u<1$. Write $\lambda$ for Lebesgue measure restricted to $(0,1)$. The quantile coupling is the law

$$
\pi_{\mathrm{HF}}=(u\mapsto(G_\mu(u),G_\nu(u)))_\#\lambda,
$$

where $\#$ denotes pushforward. Among all couplings $\pi$ of $\mu,\nu$, it is the unique one satisfying, for every real $x,y$,

$$
\pi\bigl((-\infty,x]\times(-\infty,y]\bigr)=\min\{F_\mu(x),F_\nu(y)\}.
$$

## Depends on

- [Couplings](../../monge-kantorovich-existence-theorem/couplings.md)
- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Measurability of the quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/measurable-cdf-quantile.md)
- [Inverse transform sampling](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/inverse-transform-sampling/map-cdf-quantile-restrict-icc.md)
- [The quantile function as a generalized inverse of the cdf](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile-le-iff.md)
- [Joint law of two random variables on a rectangle](../../../../Probability/distributions/distribution-functions/joint-law-of-two-random-variables/map-prod-mk-apply-prod.md)
- [Quadrant uniqueness for measures on $\mathbb{R}^d$](../../../measures/uniqueness-of-measures-on-euclidean-space/ext-of-iic-pi.md)

## Sources

- C. Boubel and N. Juillet, [*The Markov-quantile process attached to a family of marginals*](https://jep.centre-mersenne.org/item/10.5802/jep.177.pdf#page=27), Journal de l’École polytechnique, Mathématiques 9 (2022), §3.2, pp. 26–28, (11), Proposition/Definition 3.18, Definition 3.23 and Remark 3.24.
