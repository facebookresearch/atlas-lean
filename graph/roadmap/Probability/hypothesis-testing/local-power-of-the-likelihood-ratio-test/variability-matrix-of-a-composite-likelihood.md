# Variability matrix of a composite likelihood

Let $u(\theta; y) = (u_1(\theta; y), \dots, u_p(\theta; y))$ be the [composite score function](composite-score-function.md) of a composite log-likelihood of a random vector $Y$ in $\mathbb{R}^m$ with density $f(\cdot; \theta)$ with respect to a measure $\mu$ on $\mathbb{R}^m$, $\theta \in \Theta \subseteq \mathbb{R}^p$. The page assumes that, for $Y$ with density $f(\cdot; \theta)$, every entry of $u(\theta; Y)$ is square integrable. The *variability matrix* at $\theta$ is the covariance matrix of the random vector $u(\theta; Y)$ when $Y$ has density $f(\cdot; \theta)$:

$$J(\theta) = \operatorname{var}_\theta\{u(\theta; Y)\}, \qquad J(\theta)_{ab} = \operatorname{Cov}_\theta\{u_a(\theta; Y), u_b(\theta; Y)\} \quad (a, b = 1, \dots, p).$$

## Depends on

- [Composite score function](composite-score-function.md)
- [Covariance matrix of a random vector](../../moments/variances-and-covariances/covariance-matrices/cov-matrix.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Probability density function of a random variable](../../distributions/distribution-functions/probability-density-functions/pdf.md)

## Sources

- C. Varin, N. Reid and D. Firth, *An overview of composite likelihood methods*, Statistica Sinica 21 (2011), 5–42, <https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf>, Section 2.2 (p. 8).
