# Strawderman's proper Bayes minimax estimator

From dimension five on there are proper Bayes estimators of a normal mean that are minimax, hence simultaneously admissible and uniformly at least as good as the observation itself.

**Theorem (Strawderman).** Let $X \sim N_p(\theta, I_p)$, $p \ge 5$, with squared error loss. Consider the hierarchical prior $\theta \mid \lambda \sim N_p(0, \tfrac{1-\lambda}{\lambda} I_p)$ with $\lambda \in (0, 1]$ having density proportional to $\lambda^{-a}$ on $(0,1)$, where $0 \le a < 1$. Set $\delta_a(0)=0$. For $X\ne0$ the Bayes estimator is

$$
\delta_a(X) = \Bigl( 1 - \frac{r_a(\|X\|^2)}{\|X\|^2} \Bigr) X, \qquad r_a(t) = p + 2 - 2a - \frac{2 e^{-t/2}}{\int_0^1 \lambda^{p/2 - a} e^{-\lambda t/2}\, d\lambda},
$$

and $\delta_a$ is minimax, i.e. $\mathbb{E}_\theta \|\delta_a(X) - \theta\|^2 \le p$ for all $\theta$, whenever $\max(0, 3 - p/2) \le a < 1$; since the prior is proper for $a < 1$, $\delta_a$ is admissible. For $p = 5$ the stated minimax range is $a \in [1/2, 1)$.

## Expansion

The node needs: the conditional posterior mean $(1 - \lambda)X$ given $\lambda$ and the marginal posterior of $\lambda$, giving the displayed shrinkage function $r_a$; the properties that $r_a$ is nondecreasing and $0 \le r_a \le 2(p-2)$ when $3 - p/2 \le a < 1$, proved by integrating by parts in $\lambda$; and Baranchik's sufficient condition for minimaxity of estimators of the form $(1 - r(\|X\|^2)/\|X\|^2)X$. Admissibility follows because unique Bayes rules for proper priors with finite Bayes risk are admissible.

## Depends on

- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)
- [Stein's unbiased risk estimate](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-sum-sq-add-sub-pi-gaussian-real.md)

## Proof depends on

- [James–Stein dominance](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-james-stein-risk-lt.md)
- [Stein's unbiased risk estimate](../../statistical-estimation/stein-s-lemma-and-james-stein-estimation/integral-sum-sq-add-sub-pi-gaussian-real.md)
- [Baranchik's theorem on minimax shrinkage estimators](baranchik-minimax-shrinkage-estimators.md)

## Sources

- W. E. Strawderman, "Proper Bayes minimax estimators of the multivariate normal mean", *The Annals of Mathematical Statistics*, 1971, Theorem, <https://doi.org/10.1214/aoms/1177693528>.
