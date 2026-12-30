# Lower semianalyticity of the integral functional of a sign-definite lower semianalytic function

Let $Z$ be a Polish space with its [Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md) $\mathcal P(Z)$ of Borel [probability measures](../../../Probability/foundations/probability-measures/is-probability-measure.md), and let $f : Z \to [-\infty, \infty]$ be [lower semianalytic](../semianalytic-functions/lower-semianalytic-functions.md) with either $f \ge 0$ everywhere or $f \le 0$ everywhere. Then the functional $\theta_f : \mathcal P(Z) \to [-\infty, \infty]$ defined by

$$\theta_f(p) = \int_Z f(z)\, dp(z)$$

through the [completion](universal-sigma-algebra.md) of $p$ is lower semianalytic.

## Depends on

- [Lower semianalytic functions](../semianalytic-functions/lower-semianalytic-functions.md)
- [Universal σ-algebra and universally measurable maps](universal-sigma-algebra.md)
- [Probability measure](../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Probability measures on a Polish space form a Polish space](../../measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Analytic sets are universally measurable](analytic-sets-are-universally-measurable.md)
- [Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)

## Proof depends on

- [Analytic sets](analytic-set.md)
- [Analyticity of measure superlevel sets of analytic sets](analyticity-of-measure-superlevel-sets.md)
- [Closure properties of lower semianalytic functions](closure-properties-of-lower-semianalytic-functions.md)
- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md)
- [Additivity of the integral when one function is measurable](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Monotone convergence theorem](../../integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Sources

- D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete Time Case*, Academic Press, 1978 (republished by Athena Scientific, 1996), <https://web.mit.edu/dimitrib/www/SOC_1978.pdf> (PDF SHA-256 `e9b792a9e70d769073cb7ae9be5867df1ae0562c9c4fbde218e15e11977d202c`): Section 7.7, proof of Proposition 7.48 and Corollary 7.48.1, pp. 180–182. (Bertsekas and Shreve define analytic sets by Suslin schemes of closed sets, Definition 7.16, p. 160; by Proposition 7.37, p. 164, and Proposition 7.35(d), p. 160, this agrees with the linked definition.)
