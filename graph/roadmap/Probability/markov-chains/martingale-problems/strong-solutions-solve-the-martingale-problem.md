# Solutions of a stochastic differential equation solve the martingale problem

Let $E\subseteq\mathbb R$ be an interval, $b,\sigma:E\to\mathbb R$ measurable, $B$ a Brownian motion with respect to a filtration $(\mathcal F_t)$, and $X$ an $(\mathcal F_t)$-adapted process with continuous paths in $E$ satisfying

$$X_t=X_0+\int_0^tb(X_s)\,ds+\int_0^t\sigma(X_s)\,dB_s .$$

Put $Af=bf'+\tfrac12\sigma^2f''$ for $f\in C^2(E)$.

1. *Bounded case.* If $b$ and $\sigma$ are bounded on $E$ and $f\in C^2(E)$ has $f,f',f''$ bounded on $E$, then $f(X_t)-f(X_0)-\int_0^tAf(X_s)\,ds$ is a martingale, so $X$ solves the $(A,\mathcal L(X_0))$ [martingale problem](martingale-problems-generic-definition.md) on these test functions. Boundedness of the coefficients holds, for example, when they are continuous on a compact $E$; compactness of $E$ alone does not suffice for merely measurable coefficients.
2. *Localized case.* If $b$ and $\sigma$ are locally bounded and $f\in C^2(E)$, then $f(X_t)-f(X_0)-\int_0^tAf(X_s)\,ds$ is a continuous local martingale, localized by the exit times of $X$ from compact subintervals of $E$.

## Depends on

- [Ito formula for Ito processes (time-dependent, localized)](../../stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Martingale problems](martingale-problems-generic-definition.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Itô processes and their quadratic variation](../../stochastic-calculus/it-s-formula/ito-processes-and-their-quadratic-variation.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Local martingales and localization (stopped-process definition)](../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)

## Proof depends on

- [Strong progressivity of strongly adapted processes with continuous paths](strong-progressivity-from-continuous-paths.md)
- [Adaptedness of the time integral of a progressive process](../../stochastic-calculus/ordinary-integrals-of-progressive-processes/adapted-time-integral.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Localized Itô integral and integrals up to stopping times](../../stochastic-calculus/it-integral/localized-ito-integral-and-integrals-up-to-stopp.md)
- [Itô isometry for progressive integrands](../../stochastic-calculus/it-integral/lintegral-ito-integral-sq-of-is-progress.md)
- [Martingale property for progressive integrands](../../stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md)
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [The image of a compact subset under a map continuous on it](../../../Topology/compactness/compact-subsets/image-of-compact-subset.md)
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Density of cdf continuity points for the choice of exit levels](../../distributions/distribution-functions/cumulative-distribution-function/dense-cdf-continuity-points.md)
- [No atom at a continuity point of the cdf](../../distributions/distribution-functions/cumulative-distribution-function/cdf-continuous-at-singleton-null.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 5 (stochastic differential equations and martingale problems).
