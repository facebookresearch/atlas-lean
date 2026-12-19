# Sensitivity matrix of a composite likelihood

Let $u(\theta; y)$ be the [composite score function](composite-score-function.md) of a composite log-likelihood of a random vector $Y$ in $\mathbb{R}^m$ with density $f(\cdot; \theta)$ with respect to a [measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) $\mu$ on $\mathbb{R}^m$, $\theta \in \Theta \subseteq \mathbb{R}^p$. The page assumes that $\theta \mapsto u(\theta; y)$ is differentiable on $\Theta$ for every $y$ and that, for $Y$ with density $f(\cdot; \theta)$, every entry of the $p \times p$ Jacobian matrix $\nabla_\theta u(\theta; Y)$ of the composite score in $\theta$ is integrable. The *sensitivity matrix* at $\theta$ is the expectation, taken entry by entry, of minus that Jacobian matrix when $Y$ has density $f(\cdot; \theta)$:

$$H(\theta) = E_\theta\{-\nabla_\theta u(\theta; Y)\} = \int \{-\nabla_\theta u(\theta; y)\}\, f(y; \theta)\, \mu(dy).$$

## Depends on

- [Composite score function](composite-score-function.md)
- [Jacobian matrix](../../../Analysis/real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Probability density function of a random variable](../../distributions/distribution-functions/probability-density-functions/pdf.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- C. Varin, N. Reid and D. Firth, *An overview of composite likelihood methods*, Statistica Sinica 21 (2011), 5–42, <https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf>, Section 2.2, p. 8, the sensitivity matrix, written as an integral against $dy$; Section 4.1, p. 21, and Section 6.2, p. 34, pairwise likelihoods of binary data, built from the joint probabilities of pairs.
