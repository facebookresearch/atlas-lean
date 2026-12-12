# Karlin–Rubin theorem on uniformly most powerful tests

For families with monotone likelihood ratio in a statistic $T$, the test that rejects for large $T$ is uniformly most powerful for one-sided hypotheses, and its power function is nondecreasing.

**Theorem (Karlin–Rubin).** Let $\{P_\theta : \theta \in \Theta\}$, $\Theta \subseteq \mathbb{R}$, have densities $p_\theta$ with respect to a $\sigma$-finite measure $\mu$ and a monotone likelihood ratio in a real statistic $T$: for $\theta_1 < \theta_2$ the distributions $P_{\theta_1}$ and $P_{\theta_2}$ are distinct and the ratio $p_{\theta_2}(x)/p_{\theta_1}(x)$, with the convention $c/0 = +\infty$ for $c > 0$, is a nondecreasing function of $T(x)$ on the set where the densities are not both zero. Fix $\theta_0 \in \Theta$ and $0 < \alpha < 1$. For testing $H_0 : \theta \le \theta_0$ against $H_1 : \theta > \theta_0$, the test

$$
\phi(x) = \begin{cases} 1, & T(x) > c, \\ \gamma, & T(x) = c, \\ 0, & T(x) < c, \end{cases}
$$

with $c \in \mathbb{R}$ and $\gamma \in [0, 1]$ chosen so that $\mathbb{E}_{\theta_0}\phi = \alpha$, is uniformly most powerful at level $\alpha$. Its power function $\beta(\theta) = \mathbb{E}_\theta \phi$ is nondecreasing, and, because distinct parameters give distinct distributions, strictly increasing on the set of $\theta$ with $0 < \beta(\theta) < 1$.

## Expansion

The node needs the Neyman–Pearson lemma for simple hypotheses, the existence of $(c, \gamma)$ with exact size $\alpha$ (from right-continuity of the distribution function of $T$ under $P_{\theta_0}$), and the observation, proved for discrete families, that under MLR a threshold test in $T$ satisfies the Neyman–Pearson conditions for every pair $\theta_1 < \theta_2$. Hence $\phi$ is most powerful for $\theta_0$ against each $\theta > \theta_0$, and the monotonicity of power (a most powerful test has power at least its size) shows that $\sup_{\theta \le \theta_0}\mathbb{E}_\theta\phi = \alpha$.

## Depends on

- [Monotone likelihood ratio](../../hypothesis-testing/monotone-likelihood-ratio/has-monotone-likelihood-ratio-on.md)
- [Neyman–Pearson lemma](../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)

## Proof depends on

- [Monotone likelihood ratio](../../hypothesis-testing/monotone-likelihood-ratio/has-monotone-likelihood-ratio-on.md)
- [Neyman–Pearson lemma](../../hypothesis-testing/neyman-pearson-dominated-two-simple.md)
- [Threshold tests under a monotone likelihood ratio satisfy the Neyman–Pearson conditions](../../hypothesis-testing/monotone-likelihood-ratio/mlr-threshold-np-clauses.md)

## Sources

- S. Karlin and H. Rubin, "The theory of decision procedures for distributions with monotone likelihood ratio", *The Annals of Mathematical Statistics*, 1956, Theorem 1, <https://doi.org/10.1214/aoms/1177728259>.
- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, Theorem 3.4.1, <https://doi.org/10.1007/0-387-27605-X>.
