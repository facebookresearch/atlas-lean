# Girshick–Savage minimaxity of the Pitman estimator

The Pitman estimator is not only best among equivariant estimators of a location parameter but minimax among all estimators, as shown by approximating the flat prior with uniform priors on growing intervals.

**Theorem (Girshick–Savage).** In the setting of the Pitman estimator, with $X = (X_1, \dots, X_n)$ having density $f(x - \theta\mathbf{1})$ and squared error loss, assume the Pitman estimator $\delta^\ast$ has finite constant risk $r^\ast = \mathbb{E}_\theta(\delta^\ast(X) - \theta)^2$. Then $\delta^\ast$ is minimax:

$$
\sup_{\theta \in \mathbb{R}} \mathbb{E}_\theta(\delta(X) - \theta)^2 \ \ge\ r^\ast \quad \text{for every estimator } \delta ,
$$

with equality for $\delta = \delta^\ast$.

## Expansion

The proof takes priors $\pi_T$ uniform on $[-T, T]$ and shows that their Bayes risks $r_T = \inf_\delta r(\pi_T, \delta)$ converge to $r^\ast$ as $T \to \infty$. Since for any $\delta$, $\sup_\theta R(\theta, \delta) \ge r(\pi_T, \delta) \ge r_T$, letting $T \to \infty$ gives the bound. The convergence $r_T \to r^\ast$ needs a truncation argument: for $\theta$ in $[-T + \sqrt T, T - \sqrt T]$ the posterior under $\pi_T$ is close to the flat-prior posterior, so the Bayes estimator is close to $\delta^\ast$, and the contribution of the boundary region is negligible because finite risk controls the tails.

## Depends on

- [Pitman's minimum risk equivariant estimator](pitman-minimum-risk-equivariant-estimator.md)

## Proof depends on

- [Pitman's minimum risk equivariant estimator](pitman-minimum-risk-equivariant-estimator.md)
- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Sources

- M. A. Girshick and L. J. Savage, "Bayes and minimax estimates for quadratic loss functions", *Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability*, 1951, Section 4, <https://doi.org/10.1525/9780520411586-006>.
- E. L. Lehmann and G. Casella, "Theory of Point Estimation", *Springer*, 1998, Section 5.4, <https://doi.org/10.1007/b98854>.
