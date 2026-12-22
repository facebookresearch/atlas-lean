# The posterior predictive distribution

Let $\pi$ be a prior probability on a standard Borel parameter space $\Theta$, let $P_\theta$ and $Q_\theta$ be Markov kernels from $\Theta$ to standard Borel observation spaces, and let $(\theta, X, Y)$ have the law $\pi(d\theta)P_\theta(dx)Q_\theta(dy)$, so that $X$ and $Y$ are conditionally independent given $\theta$. Let $\pi(d\theta \mid x)$ be a regular version of the posterior. Then $B \mapsto \int Q_\theta(B)\,\pi(d\theta \mid x)$ is a version of the conditional law of $Y$ given $X = x$: the equality holds for almost every $x$ under the marginal law of $X$, not for every $x$.

## Depends on

- [Regular conditional distribution (kernel form)](../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)

## Proof depends on

- [Existence of regular conditional distributions (kernel form)](../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/exists-regular-conditional-distribution.md)

## Expansion

In both applications of kernel existence, the conditioning variable is $X$. The target is $\Theta$ when choosing the posterior and the state space of $Y$ when choosing a conditional law to compare with the mixture.

**Unverified:** Identify a source for the mixture formula in the stated generality and a graph link for almost-sure uniqueness of the conditional law as a measure. The defining conditional-expectation identity holds almost surely for each fixed measurable $B$; its exceptional set may depend on $B$. Comparing versions as measures requires one exceptional set of marginal probability zero, outside which they agree on every measurable $B$.

## Sources

- A. Gelman, J. B. Carlin, H. S. Stern, D. B. Dunson, A. Vehtari and D. B. Rubin, *Bayesian Data Analysis*, 3rd ed., CRC Press, 2013, Section 1.3, equation (1.4), for posterior predictive averaging.
