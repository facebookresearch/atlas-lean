# Baranchik's theorem on minimax shrinkage estimators

Any shrinkage estimator of a normal mean whose shrinkage factor is nondecreasing and bounded by $2(p-2)$ is minimax for squared error, a family containing the James–Stein and positive-part estimators.

**Theorem (Baranchik).** Let $X \sim N_p(\theta, I_p)$ with $p \ge 3$ and squared error loss. Let $r : [0, \infty) \to [0, \infty)$ be nondecreasing with

$$
0 \le r(t) \le 2(p - 2) \quad \text{for all } t \ge 0 ,
$$

and define $\delta_r(X) = \bigl(1 - r(\|X\|^2)/\|X\|^2\bigr) X$. Then for every $\theta \in \mathbb{R}^p$,

$$
\mathbb{E}_\theta \|\delta_r(X) - \theta\|^2 \le p ,
$$

so $\delta_r$ is minimax.

## Expansion

The node needs Stein's identity $\mathbb{E}[(X_i - \theta_i) g_i(X)] = \mathbb{E}[\partial_i g_i(X)]$ for weakly differentiable $g$ with integrable derivatives, giving the unbiased risk estimate $p + \|g\|^2 + 2\nabla\cdot g$ for $\delta = X + g$. With $g(x) = -r(\|x\|^2)x/\|x\|^2$ one computes $\nabla\cdot g = -(p-2)r/\|x\|^2 - 2r'(\|x\|^2)$, so the risk estimate is $p - r(2(p-2) - r)/\|X\|^2 - 4r'$, which is at most $p$ under the hypotheses. Monotone $r$ need not be differentiable; one approximates by smooth monotone functions or uses the distributional derivative.

## Depends on

- [Stein's unbiased risk estimate](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-sum-sq-add-sub-pi-gaussian-real.md)
- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)

## Proof depends on

- [Stein's unbiased risk estimate](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-sum-sq-add-sub-pi-gaussian-real.md)
- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)

## Sources

- A. J. Baranchik, "A family of minimax estimators of the mean of a multivariate normal distribution", *The Annals of Mathematical Statistics*, 1970, Theorem, <https://doi.org/10.1214/aoms/1177697104>.
