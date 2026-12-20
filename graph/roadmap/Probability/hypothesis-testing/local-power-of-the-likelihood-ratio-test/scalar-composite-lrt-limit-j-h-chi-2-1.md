# Scalar composite LRT limit (J/H) chi^2_1

Let $Y_1,Y_2,\dots$ be independent with common density $f(\cdot;\theta_0)$, $\theta_0$ an interior point of an open interval $\Theta\subseteq\mathbb R$, and let $c\ell(\theta;y)=\sum_kw_k\log f_k(y;\theta)$ be a composite log-likelihood built from marginal or conditional densities $f_k$, with $c\ell_n(\theta)=\sum_{i=1}^nc\ell(\theta;Y_i)$ and score $u(\theta;y)=\partial_\theta c\ell(\theta;y)$. Let

$$H=\mathbb E_{\theta_0}\bigl[-\partial_\theta u(\theta_0;Y)\bigr]>0,\qquad J=\operatorname{Var}_{\theta_0}\bigl[u(\theta_0;Y)\bigr]>0$$

be the sensitivity and variability. Assume the standard regularity conditions: $c\ell(\cdot;y)$ is twice continuously differentiable near $\theta_0$, $\mathbb E_{\theta_0}u(\theta_0;Y)=0$, $\partial_\theta u$ is dominated near $\theta_0$ by an integrable function, and $\widehat\theta_n$ is a consistent root of $\sum_iu(\theta;Y_i)=0$. Then

$$W_n=2\bigl(c\ell_n(\widehat\theta_n)-c\ell_n(\theta_0)\bigr)\longrightarrow\frac JH\,\chi^2_1\quad\text{in distribution},$$

the law of $(J/H)\,Z^2$ with $Z$ standard normal. Hence, for consistent estimators $\widehat H_n\to H$ and $\widehat J_n\to J$ in probability, the adjusted statistic $(\widehat H_n/\widehat J_n)\,W_n\to\chi^2_1$. When $J=H$ (information unbiasedness, for example a genuine log-likelihood) the limit is $\chi^2_1$, as in [Wilks' theorem](../score-wald-and-likelihood-ratio-tests/tendsto-in-distribution-two-mul-log-like.md). Validity of a block bootstrap for $J$ under linkage is a separate question.

## Depends on

- [Composite log-likelihood](composite-log-likelihood.md)
- [Composite score function](composite-score-function.md)
- [Sensitivity matrix of a composite likelihood](sensitivity-matrix-of-a-composite-likelihood.md)
- [Variability matrix of a composite likelihood](variability-matrix-of-a-composite-likelihood.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability density function of a random variable](../../distributions/distribution-functions/probability-density-functions/pdf.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Chi-square distribution](../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/chi-square-measure.md)
- [The square of a centred Gaussian of variance v has law v χ²₁](../score-wald-and-likelihood-ratio-tests/gaussian-real-map-sq.md)

## Proof depends on

- [Multivariate central limit theorem](../../central-limit-theorems/multivariate-central-limit-theorem/tendsto-in-distribution-inv-sqrt-smul-su.md)
- [Taylor's theorem with the Lagrange remainder](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/taylor-theorem-with-lagrange-remainder.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Slutsky's theorem (product form)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/mul-of-tendsto-in-measure-const.md)
- [Slutsky's theorem (ratio form)](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/div-of-tendsto-in-measure-const.md)
- [Pairing limits in probability](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/prod-mk.md)
- [Continuous mapping for convergence in probability to a constant](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/comp-const-of-continuous-at.md)
- [Continuous mapping theorem for weak convergence of probability measures](../../convergence-of-measures/continuous-mapping-theorem/tendsto-map-of-tendsto-of-ae-continuous.md)
- [The square of a standard normal variable is chi-square with one degree of freedom](../../distributions/continuous/gamma-and-chi-square-laws/chi-square-distribution/gaussian-real-map-sq.md)

## Expansion

No settled source read states the main clause under the conditions above. Varin, Reid and Firth (2011, Section 2.3, p. 10) state the limit $\sum_j \lambda_j Z_j^2$ of the composite likelihood ratio statistic, with a reference to the asymptotic theory of misspecified models and no list of conditions, and Pace, Salvan and Sartori (2011, Section 3.1, p. 132) state the scalar case, $\mu_1(\theta) = J(\theta)/H(\theta)$ with $\mu_1(\theta)^{-1}$ times the statistic asymptotically $\chi^2_1$, under the regularity conditions of G. Molenberghs and G. Verbeke, *Models for Discrete Longitudinal Data*, Springer, 2005, Section 9.2.2. Missing steps:

1. A uniform strong law of large numbers for $\theta \mapsto \partial_\theta u(\theta; y)$ on a compact neighbourhood of $\theta_0$, for a function continuous in $\theta$ and dominated by an integrable function. Leads: H. Rubin, *Uniform convergence of random functions with applications to statistics*, Ann. Math. Statist. 27 (1956), 200–203, Theorem 1 (p. 200), which asks for equicontinuity in $\theta$ on each set of a countable family covering almost all of the sample space; R. I. Jennrich, *Asymptotic properties of non-linear least squares estimators*, Ann. Math. Statist. 40 (1969), 633–643, Theorem 2 (p. 636).
2. The limits $\sqrt n(\widehat\theta_n - \theta_0) \to \mathcal N(0, J/H^2)$ in distribution and $W_n - \bigl(n^{-1/2}\sum_{i=1}^n u(\theta_0; Y_i)\bigr)^2/H \to 0$ in probability under the conditions above. Leads: [Wilks' expansion for a triangular array](tendsto-in-distribution-two-mul-log-like.md), whose criterion need not be a log-density and which gives $W_n \to Y^2/H$ for a limit $Y$ of the normalised score, and [Asymptotic normality of a consistent root of an estimating equation](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-normality-of-maximum-likelihood/tendsto-in-distribution-sqrt-mul-sub-of.md), which gives the first limit, both under a bound $|\partial_\theta^2 u(\theta; y)| \le M(y)$ on the third derivative of $c\ell$, with $M$ integrable; [Asymptotic normality of a consistent root of a cluster estimating equation](../../statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/estimating-equations-and-misspecified-models/tendsto-in-distribution-sqrt-smul-sub-of.md), which gives the first limit under a Lipschitz bound in $\theta$ on the derivative of the estimating function; J. T. Kent, *Robust properties of likelihood ratio tests*, Biometrika 69 (1982), 19–27, Theorem 3.1, which Pace, Salvan and Sartori (2011, p. 132) cite for the composite likelihood ratio statistic with nuisance parameters.
3. Pages for convergence in distribution, convergence in probability and the standard normal law $N(0, 1)$, which the statement uses. Leads: Mathlib's `MeasureTheory.TendstoInDistribution` (`Mathlib.MeasureTheory.Function.ConvergenceInDistribution`) and `MeasureTheory.TendstoInMeasure` (`Mathlib.MeasureTheory.Function.ConvergenceInMeasure`), and `ProbabilityTheory.gaussianReal` (`Mathlib.Probability.Distributions.Gaussian.Real`).

## Sources

- C. Varin, N. Reid and D. Firth, *An overview of composite likelihood methods*, Statistica Sinica 21 (2011), 5–42, <https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf>, Section 2.3, p. 10, equation (2.5) and the limit $\sum_j\lambda_jZ_j^2$ with $\lambda_j$ the eigenvalues of $(H^{\psi\psi})^{-1}G^{\psi\psi}$, whose scalar case is $\lambda=J/H$ (statement).
- L. Pace, A. Salvan and N. Sartori, *Adjusting composite likelihood ratio statistics*, Statistica Sinica 21 (2011), 129–148, <https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n15.pdf>, Section 2 (pp. 130–131) and Section 3.1 (p. 132), the scalar case and its adjusted statistic (statement).
- R. N. Gutenkunst, R. D. Hernandez, S. H. Williamson and C. D. Bustamante, *Inferring the joint demographic history of multiple populations from multidimensional SNP frequency data*, PLoS Genetics 5 (2009), e1000695, <https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1000695> (bootstrap with linkage; background).
