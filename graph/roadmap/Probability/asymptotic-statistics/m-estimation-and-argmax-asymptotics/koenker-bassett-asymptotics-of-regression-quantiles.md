# Koenker–Bassett asymptotics of regression quantiles

Under the design and positive-density assumptions below, regression quantiles, which minimize the asymmetric absolute loss $\rho_\tau$, are asymptotically normal at rate $\sqrt{n}$ with covariance $\tau(1-\tau) f(F^{-1}(\tau))^{-2} D^{-1}$, extending sample quantiles to the linear model.

**Theorem (Koenker–Bassett).** Let $y_i = x_i^\top \beta + u_i$, $i = 1, \dots, n$, with fixed design vectors $x_i \in \mathbb{R}^k$ whose first coordinate is $1$, and i.i.d. errors $u_i$ with distribution function $F$ having a continuous density $f$ that is positive at $F^{-1}(\tau)$, for fixed $0 < \tau < 1$. Assume $D_n = n^{-1}\sum_{i=1}^n x_i x_i^\top \to D$ positive definite and $\max_i \|x_i\| / \sqrt{n} \to 0$. Let $\rho_\tau(u) = u(\tau - \mathbf{1}\{u < 0\})$ and let $\hat\beta(\tau)$ minimize $b \mapsto \sum_{i=1}^n \rho_\tau(y_i - x_i^\top b)$. With $\beta(\tau) = \beta + F^{-1}(\tau) e_1$,

$$
\sqrt{n}\bigl(\hat\beta(\tau) - \beta(\tau)\bigr) \rightsquigarrow N_k\Bigl(0,\ \frac{\tau(1-\tau)}{f(F^{-1}(\tau))^2}\, D^{-1}\Bigr).
$$

For $0 < \tau_1 < \dots < \tau_m < 1$, assume $f(F^{-1}(\tau_i))>0$ for every $i=1,\ldots,m$. Then the joint limit is Gaussian with cross-covariances $(\min(\tau_i, \tau_j) - \tau_i \tau_j) f(F^{-1}(\tau_i))^{-1} f(F^{-1}(\tau_j))^{-1} D^{-1}$.

## Expansion

The node decomposes into convexity of the objective, which allows the convexity lemma (pointwise convergence of convex random functions implies uniform convergence on compacts); a quadratic approximation of the localized objective $\delta \mapsto \sum \rho_\tau(u_i - F^{-1}(\tau) - x_i^\top\delta/\sqrt n) - \rho_\tau(u_i - F^{-1}(\tau))$ by $-\delta^\top W_n + \tfrac12 f(F^{-1}(\tau))\delta^\top D \delta$ via Knight's identity; the Lindeberg central limit theorem for $W_n = n^{-1/2}\sum x_i(\tau - \mathbf{1}\{u_i < F^{-1}(\tau)\})$; and the argmin theorem for convex processes.

## Depends on

- [Bahadur representation of sample quantiles](bahadur-representation-of-sample-quantiles.md)

## Proof depends on

- [Bahadur representation of sample quantiles](bahadur-representation-of-sample-quantiles.md)
- [Argmax continuous mapping theorem](argmax-continuous-mapping-theorem.md)
- [Lindeberg–Feller central limit theorem](../../central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- R. Koenker and G. Bassett, "Regression quantiles", *Econometrica*, 1978, Theorem 4.1, <https://doi.org/10.2307/1913643>.
