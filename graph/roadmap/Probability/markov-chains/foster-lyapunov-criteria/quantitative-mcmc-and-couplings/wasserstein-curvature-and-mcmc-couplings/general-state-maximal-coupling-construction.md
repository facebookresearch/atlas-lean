# General-state maximal coupling construction

For any two probability measures $\mu, \nu$ on a standard Borel space with densities $p, q$ with respect to a $\sigma$-finite reference measure $\lambda$, an explicit rejection-based coupling achieves the maximal coalescence probability $1 - \|\mu - \nu\|_{\mathrm{TV}}$.

Let $(\mathcal{X}, \mathcal{B})$ be a standard Borel space with a $\sigma$-finite reference measure $\lambda$, and let $\mu(dx) = p(x) \lambda(dx)$ and $\nu(dx) = q(x) \lambda(dx)$ be probability measures with measurable densities $p, q : \mathcal{X} \to [0, \infty)$. Define the overlap mass

$$
\gamma := \int_{\mathcal{X}} \min(p(x), q(x)) \, \lambda(dx) = 1 - \|\mu - \nu\|_{\mathrm{TV}} \in [0, 1].
$$

Then there exists an explicit coupling $(X, Y)$ of $(\mu, \nu)$ satisfying $\mathbb{P}(X = Y) = \gamma$, constructed as follows:

1. If $\gamma = 1$, draw $X \sim \mu$ and set $Y = X$.
2. If $\gamma = 0$, draw $X \sim \mu$ and $Y \sim \nu$ independently.
3. If $0 < \gamma < 1$, with probability $\gamma$ draw $Z$ from the normalized overlap density $\min(p, q) / \gamma$ and set $X = Y = Z$; with probability $1 - \gamma$, draw $X$ from $(p - q)_+ / (1 - \gamma)$ and independently draw $Y$ from $(q - p)_+ / (1 - \gamma)$.

Moreover, this coupling is implementable without computing $\gamma$ via rejection sampling: draw $X \sim p$ and $W \sim \mathrm{Unif}[0, p(X)]$; if $W \le q(X)$ set $Y = X$, and otherwise repeatedly draw $Y^* \sim q$ and $W^* \sim \mathrm{Unif}[0, q(Y^*)]$ until $W^* > p(Y^*)$ and set $Y = Y^*$.

## Proof sketch

For any measurable $A \in \mathcal{B}$, in the case $0 < \gamma < 1$, $\mathbb{P}(X \in A) = \gamma \int_A \frac{\min(p,q)}{\gamma} d\lambda + (1 - \gamma) \int_A \frac{(p-q)_+}{1-\gamma} d\lambda = \int_A p \, d\lambda = \mu(A)$, and symmetrically $\mathbb{P}(Y \in A) = \nu(A)$. In the rejection algorithm, $X$ has density $p$, acceptance occurs with probability $\int \min(1, q/p) p \, d\lambda = \gamma$ producing sub-density $\min(p, q)$ on the diagonal, and conditional on rejection $Y^*$ has density proportional to $q(y) (1 - \min(1, p(y)/q(y))) = (q(y) - p(y))_+$.

## Depends on

- [Maximal couplings realize statistical distance](../../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)

## Proof depends on

- [Maximal couplings realize statistical distance](../../../../foundations/statistical-distance-and-couplings/maximal-coupling-theorem.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Coupling of two probability measures](../../../../../MeasureTheory/optimal-transport/kantorovich-duality/is-coupling.md)

## Sources

- H. Thorisson, *Coupling, Stationarity, and Regeneration*, Springer (2000), Chapter 1, §4, [DOI:10.1007/978-1-4612-1236-2](https://doi.org/10.1007/978-1-4612-1236-2).
- T. Lindvall, *Lectures on the Coupling Method*, Dover Publications (2002; originally Wiley 1992), Chapter I, §5, [Dover Publications](https://store.doverpublications.com/products/9780486421452).
- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §4.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
