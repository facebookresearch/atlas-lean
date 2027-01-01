# Quadratic expansion at a consistent scalar score root

Let $Y_1,Y_2,\ldots$ be independent random elements of a measurable space $\mathcal Y$ with common law $P$. Let $\theta_0$ belong to an open interval $\Theta\subseteq\mathbb R$. Consider a real criterion $m(t,y)$ on $\Theta\times\mathcal Y$, measurable in $y$ for each $t$. Write $u(t,y)=\partial_t m(t,y)$ wherever the derivative exists. For $n\ge1$ put

$$L_n(t)=\sum_{i=1}^n m(t,Y_i),\qquad S_n=\frac1{\sqrt n}\sum_{i=1}^n u(\theta_0,Y_i).$$

Assume the following:

- On an open interval $U\subseteq\Theta$ containing $\theta_0$, every $m(\cdot,y)$ is twice continuously differentiable. For some nonnegative $P$-integrable $M$, for $P$-almost every $y$ one has $|\partial_t u(t,y)|\le M(y)$ for all $t\in U$.
- With expectations under $P$, the score has mean zero at $\theta_0$ and

    $$H=-\mathbb E[\partial_t u(\theta_0,Y_1)]>0,\qquad 0<J=\mathbb E[u(\theta_0,Y_1)^2]<\infty.$$

- The estimators $\widehat\theta_n$ take values in $\Theta$, converge in probability to $\theta_0$ and satisfy $\sum_{i=1}^n u(\widehat\theta_n,Y_i)=0$ almost surely for each $n$. The estimators and the values $L_n(\widehat\theta_n)$ are measurable up to null sets.

Then the root has the limit law

$$\sqrt n(\widehat\theta_n-\theta_0)\Rightarrow N(0,J/H^2),$$

and the change in the criterion admits the approximation

$$2\bigl(L_n(\widehat\theta_n)-L_n(\theta_0)\bigr)-\frac{S_n^2}{H}\xrightarrow{\mathrm p}0.$$

Here $\Rightarrow$ denotes convergence in distribution and $\xrightarrow{\mathrm p}$ convergence in probability. The criterion need not be a log-density, and the root need not maximize it.

## Depends on

- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Convergence in measure and in probability](convergence-in-measure.md)
- [Convergence in distribution](../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [Gaussian distribution on the real line](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Two members of an independent family are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-indep-fun.md)
- [Measurable functions preserve independence](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Standardized central limit theorem](../../laws-of-large-numbers/classical-inequalities-and-limit-theorems/clt-standardized.md)
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Uniform strong law for dominated continuous criteria](uniform-strong-law.md)
- [Continuity of the population criterion under a uniform law](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/consistency-of-maximum-likelihood/continuous-on-pop-crit-of-tendsto-unifor.md)
- [Subsequence criterion for convergence in probability](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Slutsky's theorem for ratios](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)
- [Vanishing perturbations preserve convergence in distribution](../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/vanishing-perturbations-in-distribution.md)
- [Dividing a centered Gaussian by a nonnegative constant](../../nonparametric-survival/fine-gray-subdistribution-hazards/part-04/has-law-div-gaussian-real-sq.md)
- [Continuous mapping for weak convergence](../../convergence-of-measures/continuous-mapping-theorem/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Pairing limits in probability](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/prod-mk.md)
- [Continuous mapping for convergence in probability to a constant](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [Product of a distributionally convergent and a vanishing sequence](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/mul-tendsto-in-measure-zero.md)

## Expansion

Separate the local control of the empirical second derivative from the deterministic bounds at a stationary point. These bounds must cover a root equal to $\theta_0$ and must not require a measurable choice of an intermediate point. Unlike the [triangular-array expansion](tendsto-in-distribution-two-mul-log-like.md), this statement assumes no third derivative.

## Sources

- C. Varin, N. Reid and D. Firth, [*An overview of composite likelihood methods*](https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf), Statistica Sinica 21 (2011), §2.2, p. 8, for the score, sensitivity and variability conventions in the composite likelihood case only. The two limits for a general criterion under the hypotheses above are derived here.
