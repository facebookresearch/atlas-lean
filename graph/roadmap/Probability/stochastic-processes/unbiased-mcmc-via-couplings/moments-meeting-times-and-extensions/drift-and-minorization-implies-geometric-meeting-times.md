# Drift and minorization imply geometric meeting-time tails

If a Markov kernel satisfies a geometric Foster–Lyapunov drift condition and a minorization condition on a large enough sublevel set $\{V \le d\}$, then a faithful maximal coupling achieves exponentially decaying meeting-time tails $\mathbb{P}(\tau > t) \le C \delta^t$.

Let $P$ be a Markov transition kernel on $(\mathcal{X}, \mathcal{B})$ and suppose there exist a measurable function $V : \mathcal{X} \to [0, \infty)$, constants $\lambda \in (0, 1)$, $b \in [0, \infty)$, $d > 2b / (1 - \lambda)$, $\varepsilon \in (0, 1)$, and a probability measure $\nu$ such that $PV(x) \le \lambda V(x) + b$ for all $x \in \mathcal{X}$ and $P(x, A) \ge \varepsilon \, \nu(A)$ for all $x \in C := \{y : V(y) \le d\}$ and $A \in \mathcal{B}$. Let $\bar{P}$ be a faithful coupling of $P$ that satisfies $\bar{P}((x, y), \{(z, z) : z \in \mathcal{X}\}) \ge \varepsilon$ whenever $(x, y) \in C \times C$.

Then for any initial distribution $\pi_0$ with $\int_{\mathcal{X}} V(x) \, \pi_0(dx) < \infty$, the lag-$1$ meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\}$ has geometric tails: there exist explicit constants $C < \infty$ and $\delta \in (0, 1)$ depending only on $(\lambda, b, d, \varepsilon, \pi_0(V))$ such that

$$
\mathbb{P}(\tau > t) \le C \, \delta^t \qquad \text{for all } t \ge 0.
$$

## Proof sketch

Outside $C \times C$, the bivariate Lyapunov function $\bar{V}(x, y) = 1 + V(x) + V(y)$ satisfies $\bar{P}\bar{V}(x, y) \le \gamma \bar{V}(x, y)$ for an explicit $\gamma < 1$ since $V(x) + V(y) > d > 2b/(1-\lambda)$. Define successive return times $T_1 < T_2 < \dots$ of $(X_t, Y_{t-1})$ to $C \times C$. The drift inequality implies uniform exponential moments $\sup_{(x,y) \in C \times C} \mathbb{E}_{(x,y)}[\kappa^{T_1}] < \infty$ for some $\kappa > 1$, while each visit to $C \times C$ triggers coalescence with probability at least $\varepsilon$ independently of the past; combining these via the strong Markov property yields $\mathbb{E}[\delta^{-\tau}] < \infty$ for a suitable $\delta \in (0, 1)$.

## Depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Drift recursion bound for expectations along the chain](../../../markov-chains/foster-lyapunov-criteria/drift-and-hitting-bounds-for-iterated-random-map/lintegral-run-le-geom.md)
- [Doeblin's argument](../../../markov-chains/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)
- [Foster's criterion for positive recurrence](../../../markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Drift recursion bound for expectations along the chain](../../../markov-chains/foster-lyapunov-criteria/drift-and-hitting-bounds-for-iterated-random-map/lintegral-run-le-geom.md)
- [Doeblin's argument](../../../markov-chains/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)
- [Strong Markov property for a.s.-finite stopping times](../../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Optional stopping for submartingales at a bounded stopping time](../../../martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §3.2 (Proposition 4), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- L. Middleton, G. Deligiannidis, A. Doucet, and P. E. Jacob, *Unbiased Markov chain Monte Carlo for intractable target distributions*, Electronic Journal of Statistics 14(2) (2020), 2842–2891, §3, [DOI:10.1214/20-EJS1727](https://doi.org/10.1214/20-EJS1727).
