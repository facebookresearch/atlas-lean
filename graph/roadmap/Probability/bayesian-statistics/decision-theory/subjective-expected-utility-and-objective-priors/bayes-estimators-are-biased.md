# Bayes estimators under squared error with a proper prior and positive Bayes risk are biased

Under squared-error loss, a Bayes estimator with respect to a proper prior can be unbiased only if its Bayes risk is zero, so for a square-integrable estimand and positive Bayes risk no unbiased estimator is Bayes.

**Theorem (Bickel–Blackwell).** Let $\theta\sim\Pi$ be a parameter with a proper prior and $X\mid\theta\sim P_\theta$, and let $g$ be a real function with $E[g(\theta)^2]<\infty$. Let $\delta(X)=E[g(\theta)\mid X]$ be the Bayes estimator of $g(\theta)$ under squared-error loss. If $\delta$ is unbiased, that is $E[\delta(X)\mid\theta]=g(\theta)$ for $\Pi$-almost every $\theta$, then

$$
E\bigl[(\delta(X)-g(\theta))^2\bigr]=0 ,
$$

so $\delta(X)=g(\theta)$ almost surely under the joint law. In particular, if the Bayes risk is positive, no unbiased estimator of $g(\theta)$ is a Bayes estimator.

The proof is two applications of the tower property: $E[\delta(X)g(\theta)]$ equals both $E[\delta(X)^2]$ (conditioning on $X$) and $E[g(\theta)^2]$ (conditioning on $\theta$).

## Expansion

Recall that the posterior mean is the Bayes estimator under squared loss when $E[g(\theta)^2]<\infty$. Compute $E[\delta(X)g(\theta)]$ by conditioning on $X$, giving $E[\delta^2]$, and by conditioning on $\theta$ using unbiasedness, giving $E[g(\theta)^2]$. Expand $E[(\delta-g)^2]=E\delta^2-2E[\delta g]+Eg^2=0$. State the extension to weighted squared loss and the failure for improper priors, where unbiased generalized Bayes estimators exist.

## Depends on

- [The posterior mean is a Bayes estimator for squared loss](../../../../ComputerScience/machine-learning/supervised-learning/bayes-estimators-for-squared-and-absolute-loss/is-bayes-estimator.md)

## Proof depends on

- [The posterior mean is a Bayes estimator for squared loss](../../../../ComputerScience/machine-learning/supervised-learning/bayes-estimators-for-squared-and-absolute-loss/is-bayes-estimator.md)

## Sources

- P. J. Bickel and D. Blackwell, *A note on Bayes estimates*, Annals of Mathematical Statistics 38(6) (1967), 1907–1911, <https://doi.org/10.1214/aoms/1177698625>.
- E. L. Lehmann and G. Casella, *Theory of Point Estimation*, 2nd edition, Springer (1998), Chapter 4, Section 4.2, <https://doi.org/10.1007/b98854>.
