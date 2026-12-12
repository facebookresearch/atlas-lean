# Stein's improved estimator of a normal variance

Even the best scale-equivariant estimator of a normal variance is inadmissible when the mean is unknown: shrinking towards the estimator that pretends the mean is zero improves it whenever the sample mean is small.

**Theorem (Stein).** Let $X_1, \dots, X_n$ be i.i.d. $N(\mu, \sigma^2)$ with $n \ge 2$ and both parameters unknown, let $\bar X$ be the sample mean and $S = \sum_{i=1}^n (X_i - \bar X)^2$. Under the scale-invariant loss $L(\sigma^2, a) = (a/\sigma^2 - 1)^2$, the best estimator of the form $cS$ is $S/(n+1)$, which is minimum risk among estimators equivariant under location and scale changes. It is inadmissible: the estimator

$$
\delta^\ast = \min\Bigl\{ \frac{S}{n+1},\ \frac{S + n \bar X^2}{n + 2} \Bigr\}
$$

satisfies $\mathbb{E}_{\mu,\sigma}\, L(\sigma^2, \delta^\ast) < \mathbb{E}_{\mu,\sigma}\, L(\sigma^2, S/(n+1))$ for all $(\mu, \sigma^2) \in \mathbb{R} \times (0, \infty)$.

## Expansion

The node needs: independence of $\bar X$ and $S$ with $S/\sigma^2 \sim \chi^2_{n-1}$; reduction to estimators of the form $\phi(Z) S$ with $Z = \sqrt n \bar X/\sqrt S$, which are equivariant only under scale; a conditional argument showing that for each fixed value of $Z$ the conditional risk is a convex quadratic in $\phi$ minimized at $\phi^\ast(z) = \mathbb{E}[S/\sigma^2 \mid z] / \mathbb{E}[S^2/\sigma^4 \mid z]$, which is smaller than $1/(n+1)$ when $z^2$ is small; and the computation that truncating $\phi$ at $(1 + z^2)/(n+2)$ strictly lowers the conditional risk on a set of positive probability for every $\mu$.

## Depends on

- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)

## Proof depends on

- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)

## Sources

- C. Stein, "Inadmissibility of the usual estimator for the variance of a normal distribution with unknown mean", *Annals of the Institute of Statistical Mathematics*, 1964, Section 2, <https://doi.org/10.1007/bf02868569>.
