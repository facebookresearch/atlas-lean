# Rosenthal quantitative drift-and-minorization convergence bound

Rosenthal's theorem turns a univariate Foster–Lyapunov drift condition and a small-set minorization into an explicit non-asymptotic upper bound on total-variation distance to stationarity after $n$ steps via coupling of the chain upon simultaneous visits to the small set.

Let $P$ be a Markov transition kernel on $(\mathcal{X}, \mathcal{B})$ with invariant probability measure $\pi$. Suppose there exist a measurable function $V : \mathcal{X} \to [0, \infty)$, constants $\lambda \in (0, 1)$, $b \in [0, \infty)$, $d > 2b / (1 - \lambda)$, $\varepsilon \in (0, 1)$, and a probability measure $\nu$ such that:

1. (Drift) $PV(x) \le \lambda V(x) + b$ for all $x \in \mathcal{X}$.
2. (Minorization on $C = \{x : V(x) \le d\}$) $P(x, A) \ge \varepsilon \, \nu(A)$ for all $x \in C$ and $A \in \mathcal{B}$.

Set $\alpha^{-1} := \frac{1 + 2b + \lambda d}{1 + d} < 1$ and $\Lambda := 1 + 2(b + \lambda d) > 1$. Then for any initial distribution $\mu$, any $r \in (0, 1)$, and every $n \ge 1$,

$$
\|\mu P^n - \pi\|_{\mathrm{TV}} \le (1 - \varepsilon)^{\lfloor r n \rfloor} + \bigl(\alpha^{-(1-r)} \Lambda^r\bigr)^n \left(1 + \frac{b}{1 - \lambda} + \int_{\mathcal{X}} V(x) \, \mu(dx)\right),
$$

where choosing $r \in (0, 1)$ small enough makes $\alpha^{-(1-r)} \Lambda^r < 1$, giving an explicit geometric decay rate.

## Proof sketch

Couple a chain $X_n$ started from $\mu$ and a stationary copy $Y_n$ started from $\pi$ so that whenever $(X_n, Y_n) \in C \times C$ they coalesce with probability $\varepsilon$ via the common minorization component $\nu$, and move independently via the residual kernels otherwise. Split the event $\{\tau > n\}$ according to whether the pair visits $C \times C$ at least $\lfloor rn \rfloor$ times: each visit fails to coalesce with probability $1 - \varepsilon$, while fewer than $\lfloor rn \rfloor$ visits are bounded by Markov's inequality applied to the bivariate Lyapunov supermartingale $\bar V(x, y) = \frac{1}{2}(V(x) + V(y))$.

## Depends on

- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Markovian couplings bound total-variation mixing](../../../mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Small sets and minorization conditions](small-sets-and-minorization-condition.md)
- [Geometric Foster–Lyapunov drift condition](foster-lyapunov-geometric-drift-condition.md)
- [Markovian couplings bound total-variation mixing](../../../mixing-times-and-card-shuffling/mixing-time-bounds/coupling-and-total-variation-mixing/markovian-coupling-bound.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/distances-between-probability-measures/total-variation-distance/total-variation-dist.md)
- [Drift recursion bound for expectations along the chain](../../drift-and-hitting-bounds-for-iterated-random-map/lintegral-run-le-geom.md)

## Sources

- J. S. Rosenthal, *Minorization conditions and convergence rates for Markov chain Monte Carlo*, Journal of the American Statistical Association 90(430) (1995), 558–566, Theorem 12, [DOI:10.1080/01621459.1995.10476548](https://doi.org/10.1080/01621459.1995.10476548).
- G. O. Roberts and J. S. Rosenthal, *General state space Markov chains and MCMC algorithms*, Probability Surveys 1 (2004), 20–71, Theorem 12, [DOI:10.1214/154957804100000024](https://doi.org/10.1214/154957804100000024).
