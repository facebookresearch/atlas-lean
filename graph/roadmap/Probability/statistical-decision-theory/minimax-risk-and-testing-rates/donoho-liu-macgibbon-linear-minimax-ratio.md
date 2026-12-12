# Donoho–Liu–MacGibbon bound on linear minimax risk

Over nonempty compact convex orthosymmetric sets that are also quadratically convex, such as compact hyperrectangles centred at zero, in the Gaussian sequence model, the best linear estimator is within a factor 1.25 of the minimax risk among all estimators.

**Theorem (Donoho–Liu–MacGibbon).** In the Gaussian sequence model $y_j = \theta_j + \sigma z_j$ with $\sigma > 0$ and i.i.d. $z_j \sim N(0,1)$, let $\Theta \subseteq \ell^2$ be nonempty, compact, convex, orthosymmetric (closed under sign changes of coordinates) and quadratically convex (the set $\{(\theta_j^2)_j : \theta \in \Theta\}$ is convex). Let $R_N(\Theta)$ and $R_L(\Theta)$ be the minimax squared-error risks over all estimators and over linear (coordinatewise) estimators. Then

$$
R_L(\Theta) \le \mu^\ast R_N(\Theta), \qquad \mu^\ast = \sup_{\tau > 0} \frac{\rho_L(\tau)}{\rho_N(\tau)} \le 1.25,
$$

where $\rho_L(\tau) = \tau^2/(1 + \tau^2)$ and $\rho_N(\tau)$ are the linear and nonlinear minimax risks for estimating $\theta \in [-\tau, \tau]$ from $y \sim N(\theta, 1)$. For hyperrectangles $\Theta = \prod_j [-\tau_j, \tau_j]$ the inequality $\rho_L(\tau_j/\sigma) \le \mu^\ast \rho_N(\tau_j/\sigma)$ holds in every coordinate, also when $\tau_j = 0$.

## Expansion

The node needs: the one-dimensional bounded normal mean problem and the inequality $\rho_L(\tau) \le 1.25\, \rho_N(\tau)$, proved by a numerical-analytic comparison with two-point and three-point priors (upper bound for $\rho_L$, lower bound for $\rho_N$); additivity of minimax risk over product sets (hyperrectangles); and the reduction of quadratically convex orthosymmetric sets to their hardest hyperrectangular subproblem, which uses a minimax theorem on the convex set of squared coordinates.

## Depends on

- [Anderson's lemma for Gaussian convolutions](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/anderson-lemma-for-gaussian-convolutions.md)

## Proof depends on

- [Anderson's lemma for Gaussian convolutions](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/anderson-lemma-for-gaussian-convolutions.md)
- [Le Cam's convex-hull minimax lower bound](le-cam-convex-hull-lower-bound.md)

## Sources

- D. L. Donoho, R. C. Liu and B. MacGibbon, "Minimax risk over hyperrectangles, and implications", *The Annals of Statistics*, 1990, Section 2, <https://doi.org/10.1214/aos/1176347758>.
