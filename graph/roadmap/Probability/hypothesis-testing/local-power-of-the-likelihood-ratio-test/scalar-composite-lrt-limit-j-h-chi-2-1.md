# Scalar composite likelihood-ratio limit and adjustment

Let $Y_1,Y_2,\ldots$ be independent random vectors with common density $f(\cdot;\theta_0)$, where $\theta_0$ belongs to an open interval $\Theta\subseteq\mathbb R$. For a finite family of marginal or conditional component densities $f_k$ from this model and fixed weights $w_k\ge 0$ ($1\le k\le K$), write the composite log-likelihood and its score (where the derivative exists) as

$$c\ell(t;y)=\sum_{k=1}^K w_k\log f_k(y;t),\qquad u(t;y)=\partial_t c\ell(t;y).$$

For $n\ge1$ put $c\ell_n(t)=\sum_{i=1}^n c\ell(t;Y_i)$. Use real-valued log-likelihoods, measurable in the observation for each parameter, and take all estimators and statistics to be measurable up to null sets. The derivative assumptions below concern the sum $c\ell$, not the individual components.

Assume that on an open interval $U\subseteq\Theta$ containing $\theta_0$, every $c\ell(\cdot;y)$ is twice continuously differentiable. For almost every $y$ under the common law, suppose $|\partial_t u(t;y)|\le M(y)$ for every $t\in U$, with $M$ integrable under that law. Assume $\mathbb E_{\theta_0}u(\theta_0;Y_1)=0$ and let the sensitivity $H$ and variability $J$ be finite and strictly positive:

$$H=-\mathbb E_{\theta_0}[\partial_t u(\theta_0;Y_1)],\qquad J=\operatorname{Var}_{\theta_0}[u(\theta_0;Y_1)].$$

Let $\widehat\theta_n\in\Theta$ converge in probability to $\theta_0$ and solve $\sum_{i=1}^n u(\widehat\theta_n;Y_i)=0$ almost surely for each $n$. No global maximization is required. Then, for $Z\sim N(0,1)$, the composite likelihood-ratio statistic satisfies

$$W_n=2\bigl(c\ell_n(\widehat\theta_n)-c\ell_n(\theta_0)\bigr)\Rightarrow\frac JH Z^2\qquad\text{in distribution}.$$

The limit law is $(J/H)\,\chi^2_1$. If $J=H$ at the null, in particular for an [information-unbiased composite score](information-unbiased-composite-score.md), the unadjusted limit is $\chi^2_1$ as in [Wilks' theorem](../score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-log-like.md).

For any estimators $\widehat H_n\to H$ and $\widehat J_n\to J$ in probability, the adjusted statistic satisfies

$$\frac{\widehat H_n}{\widehat J_n}W_n\Rightarrow\chi^2_1,$$

with the statistic set to zero when $\widehat J_n=0$.

## Depends on

- [Composite log-likelihood](composite-log-likelihood.md)
- [Composite score function](composite-score-function.md)
- [Sensitivity matrix of a composite likelihood](sensitivity-matrix-of-a-composite-likelihood.md)
- [Variability matrix of a composite likelihood](variability-matrix-of-a-composite-likelihood.md)
- [Information-unbiased composite score](information-unbiased-composite-score.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability density function of a random variable](../../distributions/distribution-functions/probability-density-functions/pdf.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Convergence in measure and in probability](convergence-in-measure.md)
- [Convergence in distribution](../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [Gaussian distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Chi-square distribution](../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)

## Proof depends on

- [Quadratic expansion at a consistent scalar score root](quadratic-expansion-at-a-consistent-root.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Measurable functions preserve independence](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Standardized central limit theorem](../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/clt-standardized.md)
- [Continuous mapping for weak convergence](../../convergence-of-measures/continuous-mapping-theorem/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Vanishing perturbations preserve convergence in distribution](../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/vanishing-perturbations-in-distribution.md)
- [The square of a standard normal variable has law $\chi^2_1$](../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/gaussian-real-map-sq.md)
- [Pairing limits in probability](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/prod-mk.md)
- [Continuous mapping for convergence in probability to a constant](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [Slutsky's theorem for products](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/mul-of-tendsto-in-measure-const.md)

## Expansion

The [uniform strong law](uniform-strong-law.md) and [quadratic expansion](quadratic-expansion-at-a-consistent-root.md) supply the local criterion results. The composite specialization needs the scalar score and its moments at the null, and the adjustment needs only consistency of the two estimators. Validity of a block bootstrap for $J$ under linkage is a separate question.

## Sources

The limits under the stated local assumptions, for a consistent root and with arbitrary consistent plug-in estimators, are derived here. The references supply the following conventions only:

- C. Varin, N. Reid and D. Firth, [*An overview of composite likelihood methods*](https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf), Statistica Sinica 21 (2011), §§2.1–2.3, pp. 6–10, for the composite log-likelihood, score, per-observation $H$ and $J$, information unbiasedness and the normalization in (2.5) at a maximizer.
- L. Pace, A. Salvan and N. Sartori, [*Adjusting composite likelihood ratio statistics*](https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n15.pdf), Statistica Sinica 21 (2011), §2, p. 131 and §3.1, p. 132, (3.1), for the scalar rescaling convention with factor $H/J$.
