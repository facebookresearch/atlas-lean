# MAP estimators are minimizers of the Onsager-Machlup functional

For posteriors whose density with respect to a Gaussian prior is proportional to $e^{-\Phi}$ with a potential $\Phi$ that is bounded below and locally Lipschitz, maximum a posteriori estimators defined by small-ball probabilities exist and are exactly the minimizers of the Onsager-Machlup functional.

**Theorem (Dashti–Law–Stuart–Voss).** Let $\mu_0$ be a centered Gaussian measure on a separable Banach space $X$ with Cameron–Martin space $(E,\|\cdot\|_E)$, and let

$$
\mu^y(du)=\frac{1}{Z(y)}\exp\bigl(-\Phi(u;y)\bigr)\mu_0(du),\qquad Z(y)=\int_X\exp\bigl(-\Phi(u;y)\bigr)\mu_0(du),
$$

where $\Phi(\cdot;y)$ is bounded below, locally bounded above and locally Lipschitz on $X$, so that $0<Z(y)<\infty$. Call $z\in X$ a MAP estimator if

$$
\lim_{\delta\to0}\frac{\mu^y(B_\delta(z))}{\sup_{w\in X}\mu^y(B_\delta(w))}=1,
$$

with $B_\delta(z)$ the open ball of radius $\delta$. Then MAP estimators exist, every MAP estimator belongs to $E$, and they are exactly the minimizers over $E$ of the Onsager–Machlup functional

$$
I(u)=\Phi(u;y)+\tfrac12\|u\|_E^2 .
$$

The ratio of small-ball probabilities $\mu^y(B_\delta(z_1))/\mu^y(B_\delta(z_2))$ tends to $\exp(I(z_2)-I(z_1))$ for $z_1,z_2\in E$, which is why $I$ plays the role of a negative log density.

## Expansion

Recall Gaussian measures on Banach spaces, Cameron–Martin spaces and the Cameron–Martin formula for shifted small balls. Prove the ratio limit for small-ball probabilities of the posterior at points of $E$, using local Lipschitz continuity of $\Phi$. Show existence of minimizers of $I$ over $E$ by weak lower semicontinuity and coercivity, and prove that any family of relative near-maximizers of $\mu^y(B_\delta(\cdot))$, points whose ball probability divided by the supremum tends to $1$, converges along subsequences to a minimizer, which yields the equivalence.

## Depends on

- [Posterior measure of a potential](../posterior.md)

## Proof depends on

- [Posterior measure of a potential](../posterior.md)
- [Hellinger perturbation bound for posteriors](../hellinger-dist-posterior-le.md)

## Sources

- M. Dashti, K. J. H. Law, A. M. Stuart and J. Voss, *MAP estimators and their consistency in Bayesian nonparametric inverse problems*, Inverse Problems 29(9) (2013), 095017, Section 3, <https://doi.org/10.1088/0266-5611/29/9/095017>.
