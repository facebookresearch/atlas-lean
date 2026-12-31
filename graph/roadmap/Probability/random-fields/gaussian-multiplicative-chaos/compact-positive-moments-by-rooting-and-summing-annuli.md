# Compact positive moments by rooting and summing annuli

Let $d\ge 1$ be an integer and $D\subset\mathbb R^d$ a bounded domain. Let $h$ be a centered Gaussian random distribution on $D$ with covariance kernel $\log(1/|x-y|)+g(x,y)$, where $g$ is continuous on $D\times D$ and bounded on compact subsets.

Fix $0\lt\gamma\lt\sqrt{2d}$. Take a standard mollification $h_\varepsilon(x)=h(\rho_\varepsilon(x-\cdot))$ with $\rho_\varepsilon(u)=\varepsilon^{-d}\rho(u/\varepsilon)$ for a fixed nonnegative smooth compactly supported $\rho$ of integral one. Use the mollification where the test function is supported in $D$. Let $M_\gamma$ be the subcritical Gaussian multiplicative chaos, the weak limit in probability as $\varepsilon\downarrow 0$ of the measures

$$
M_\varepsilon(dx)=\exp\!\left(\gamma h_\varepsilon(x)-\frac{\gamma^2}{2}\operatorname{Var}(h_\varepsilon(x))\right)\,dx,
$$

with $dx$ denoting Lebesgue measure.

For every compact $K\subset D$ and every real $0\lt q\lt 2d/\gamma^2$, there is an $\varepsilon_0>0$ such that the mollifications are defined on $K$ for $0\lt\varepsilon\le\varepsilon_0$ and

$$
\sup_{0\lt\varepsilon\le\varepsilon_0}\mathbb E[M_\varepsilon(K)^q]\lt\infty,
\qquad
\mathbb E[M_\gamma(K)^q]\lt\infty.
$$

No condition on the boundary of $K$ is required. For $K=\varnothing$ both quantities are zero, with $0^q=0$.

## Depends on

- [Log-correlated Gaussian field](log-correlated-gaussian-field.md)
- [Rescaling a mollifier](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/mollifier-rescaled.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md), for the measures and their normalization.

## Proof depends on

- [Local moment scaling for mollified logarithmic chaos](local-moment-scaling-for-mollified-logarithmic-chaos.md), applied at order $q-1$ when $q>1$.
- [Mean of the log-normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/log-normal-distribution/integral-id-log-normal-measure.md)
- [Multivariate normal distribution](../../distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md), including singular covariance matrices.
- [Cameron–Martin translation density](../../distributions/continuous/cameron-martin/translation-density.md), for the Gaussian shift at the root.
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Jensen's inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)
- [Triangle inequality for the $L^p$ seminorm](../../../MeasureTheory/lp-spaces/triangle-inequality-for-lp-seminorms/e-lp-norm-add-le.md)
- [Kahane's theorem on subcritical Gaussian multiplicative chaos](kahane-gaussian-multiplicative-chaos-existence.md), for convergence in probability against continuous functions of compact support.
- [Urysohn's lemma](../../../Topology/general-topology/urysohn-lemma.md)
- [An almost everywhere convergent subsequence from convergence in measure](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)

## Sources

- R. Rhodes and V. Vargas, *Gaussian multiplicative chaos and applications: a review*, Probab. Surv. 11 (2014), 315–392, [Project Euclid](https://doi.org/10.1214/13-PS218), Section 2, Theorem 2.11 (not read; unverified), for context on positive moments.
- The uniform moment bound and its consequence for the limiting mass are derived here.
