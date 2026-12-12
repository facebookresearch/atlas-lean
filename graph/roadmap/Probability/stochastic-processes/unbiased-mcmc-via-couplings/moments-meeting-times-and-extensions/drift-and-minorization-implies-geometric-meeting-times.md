# Drift and minorization imply geometric meeting times

If an irreducible, aperiodic, $\pi$-invariant Markov kernel satisfies a geometric Foster–Lyapunov drift condition toward a small sublevel set $\mathcal{C} = \{V \le L\}$ on which the coupled kernel meets with probability at least $\varepsilon > 0$, then the lag-$1$ meeting time $\tau$ has geometric tails.

Suppose $P$ is a $\pi$-invariant, $\varphi$-irreducible, and aperiodic Markov transition kernel on $(\mathcal{X}, \mathcal{B})$, and suppose there exist a measurable function $V : \mathcal{X} \to [1, \infty)$, constants $\lambda \in (0, 1)$ and $b < \infty$, and a small set $\mathcal{C} = \{x \in \mathcal{X} : V(x) \le L\}$ satisfying $\lambda + b / (1 + L) < 1$ such that

$$
P V(x) \le \lambda V(x) + b \, \mathbf{1}_{\mathcal{C}}(x) \qquad \text{for all } x \in \mathcal{X}.
$$

Let $\bar{P}$ be a faithful coupling of $P$ with itself, started with initial law $\pi_0$ satisfying $\pi_0(V) < \infty$, and suppose there exists $\varepsilon \in (0, 1)$ such that

$$
\inf_{(x, y) \in \mathcal{C} \times \mathcal{C}} \bar{P}\bigl((x, y), \mathcal{D}\bigr) \ge \varepsilon,
$$

where $\mathcal{D} = \{(x, x) : x \in \mathcal{X}\}$ is the diagonal. Then there exist a finite constant $C' < \infty$ and $\kappa \in (0, 1)$ such that the lag-$1$ meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\}$ satisfies

$$
\mathbb{P}(\tau > n) \le C' \, \pi_0(V) \, \kappa^n \qquad \text{for all } n \ge 1.
$$

## Depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Drift recursion bound for expectations along the chain](../../../markov-chains/foster-lyapunov-criteria/drift-and-hitting-bounds-for-iterated-random-map/lintegral-run-le-geom.md)
- [Doeblin's argument](../../../markov-chains/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)
- [Foster's criterion for positive recurrence](../../../markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Drift recursion bound for expectations along the chain](../../../markov-chains/foster-lyapunov-criteria/drift-and-hitting-bounds-for-iterated-random-map/lintegral-run-le-geom.md)
- [Doeblin's argument](../../../markov-chains/convergence-theorem-for-finite-markov-chains/tv-dist-pow-le-of-minorization.md)
- [Foster's criterion for positive recurrence](../../../markov-chains/foster-lyapunov-criteria/foster-s-criterion-for-positive-recurrence.md)
- [Strong Markov property for a.s.-finite stopping times](../../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Optional stopping for submartingales at a bounded stopping time](../../../martingales/optional-stopping-theorem/bounded-optional-stopping.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §3.2 (Proposition 4), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
