# Asymptotic normality of the difference of two sample proportions

Let $X \sim \mathrm{Bin}(m, p_1)$ and $Y \sim \mathrm{Bin}(n, p_2)$ be independent with $p_1, p_2 \in (0, 1)$, and let $m, n \to \infty$ with $m/(m+n) \to \kappa \in (0, 1)$. Put $\hat p_1 = X/m$, $\hat p_2 = Y/n$, $V = \hat p_1(1 - \hat p_1)/m + \hat p_2(1 - \hat p_2)/n$, and $Z = (\hat p_1 - \hat p_2 - (p_1 - p_2))/\sqrt V$ when $V > 0$, $Z = 0$ when $V = 0$. Then $Z$ converges in distribution to $N(0, 1)$, since $P(V = 0) \to 0$, and for $0 < \alpha < 1$ the Wald interval $\hat p_1 - \hat p_2 \pm z_{1-\alpha/2}\sqrt V$ has coverage tending to $1 - \alpha$. The coverage is asymptotic, not exact.

## Depends on

- [Wald interval for the difference of two proportions](wald-interval-for-the-difference-of-two-proportions.md)
- [Binomial law as a probability measure](../../central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Quantile function of a real measure](../../distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Proof depends on

- [Convergence in distribution](../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [Gaussian distribution on the real line with mean $0$ and variance $1$](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Bernoulli random variable](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Independent random variables with prescribed laws](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/exists-has-law-indep-fun.md)
- [Coordinates of a product of probability spaces are independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-infinite-pi.md)
- [Existence of an array of independent uniform variables](../../branching-processes/galton-watson-process/exists-is-uniform-array.md)
- [Independence of disjoint groups of independent σ-algebras](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [De Moivre–Laplace limit theorem, convergence in distribution](../../central-limit-theorems/de-moivre-laplace-theorem/de-moivre-laplace-tendsto-in-distributio.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Convergence in distribution along a reindexing](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-tendsto.md)
- [Convergence in distribution depends only on the laws of the terms](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/congr-map.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [A convergent deterministic sequence converges in probability](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/tendsto-in-measure-const-of-tendsto.md)
- [Slutsky's theorem (product form)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/mul-of-tendsto-in-measure-const.md)
- [Functions of disjoint blocks of independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)
- [Joint convergence in distribution of two independent blocks](../../random-walks/tendsto-in-distribution-to-lp-of-indep-f.md)
- [Continuous mapping theorem](../../convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Affine contrasts of independent normal variables](../../distributions/has-law-affine-normal.md)
- [Finite sums of independent centred Gaussian variables](../../distributions/continuous/gaussian-and-log-normal-laws/has-law-partial-sum.md)
- [Convergence in distribution depends on the limit only through its law](../../convergence-of-measures/slutsky-s-theorem-and-the-delta-method/congr-has-law.md)
- [Consistency from a scaled limit in distribution](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/tendsto-in-measure-of-smul-sub.md)
- [Pairing limits in probability](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/prod-mk.md)
- [Pairing a limit in probability with a deterministic limit](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/prod-mk-of-tendsto.md)
- [Continuous mapping for convergence in probability to a constant](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [Convergence in measure in the textbook ε-formulation](../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)
- [Slutsky's theorem (ratio form)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)
- [Wald interval membership as a studentized event](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-inference-for-survival-estimators/mem-wald-interval-div-sqrt-iff.md)
- [Studentized limit probabilities](../../nonparametric-survival/survival-regression-and-large-sample-theory/large-sample-inference-for-survival-estimators/tendsto-measure-real-abs-le-mul.md)
- [Cdf Quantile gaussian Real pos](../../distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/cdf-quantile-gaussian-real-pos.md)
- [Gaussian probability of a symmetric interval](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-real-real-icc-eq-erf.md)
- [Error function as a rescaled normal cdf](../../distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/erf-eq-two-mul-cdf-sub-one.md)
- [Quantile inversion under a continuous cdf](../../distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/cdf-cdf-quantile-eq-of-continuous.md)
- [Continuous cdf gaussian Real](../../distributions/continuous/gaussian-and-log-normal-laws/continuity-of-the-gaussian-cdf/continuous-cdf-gaussian-real.md)

## Expansion

- A settled source for the statement as it stands: the limit law of $Z$, with its convention on the event $V = 0$, and the limit of the coverage. Leads: A. Agresti, *Categorical Data Analysis*, 3rd ed., Wiley, 2013, Chapter 3; G. Casella and R. L. Berger, *Statistical Inference*, 2nd ed., Duxbury, 2002, Section 10.4; E. L. Lehmann, *Elements of Large-Sample Theory*, Springer, 1999; R. G. Newcombe, *Interval estimation for the difference between independent proportions: comparison of eleven methods*, *Statistics in Medicine* 17 (1998), 873–890; A. Agresti and B. Caffo, *Simple and effective confidence intervals for proportions and differences of proportions result from adding two successes and two failures*, *The American Statistician* 54 (2000), 280–288. None of the five was read.

## Sources

- The statement is derived on this page from its definitions and the linked results; no external source is followed.
