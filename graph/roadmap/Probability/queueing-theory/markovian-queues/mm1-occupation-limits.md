# Long-run queue length and occupation fractions in the M/M/1 queue

Let $X$ be the [M/M/1 queue-length chain](mm1-stationarity-and-recurrence.md) with arrival
rate $\lambda>0$ and service rate $\mu>0$. The following limits hold almost surely from
every initial state.

If $\lambda<\mu$, set $\rho=\lambda/\mu$. The time-average number in the system, including
the customer in service, satisfies

$$
\lim_{T\to\infty}\frac{1}{T}\int_0^T X_t\,dt
=\sum_{n\ge 0} n(1-\rho)\rho^n=\frac{\rho}{1-\rho}.
$$

If $\lambda\ge\mu$, the fraction of time spent at each fixed queue length tends to zero:

$$
\lim_{T\to\infty}\frac{1}{T}\int_0^T \mathbf{1}_{\{X_t=n\}}\,dt=0
\qquad(n=0,1,2,\ldots).
$$

These are averages over time. Waiting times of individual customers require a customer-level
model; the relation between mean queue length and mean sojourn time is a separate result,
[Little's law](../littles-law/littles-law.md).

## Depends on

- [Stationarity and recurrence of the M/M/1 queue](mm1-stationarity-and-recurrence.md): the chain and its classification by arrival and service rates.

## Proof depends on

- [Time averages for unbounded nonnegative continuous-time chain rewards](time-averages-for-unbounded-nonnegative-continuous-time-chain-rewards.md), with $f(n)=n$ when $\lambda<\mu$.
- [Mean of the geometric law](../../distributions/discrete/geometric-distribution/has-sum-mul-geometric-trials-pmf.md), with success probability $1-\rho$ and trials numbered from one.
- [A return probability below one gives finitely many visits](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/ae-exists-visit-eq-top.md) and [finitely many visits give zero occupation fraction](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/tendsto-integral-indicator-div-zero.md).
- [Visits to a recurrent state](../../../Chemistry/chemical-kinetics/regeneration-of-stochastic-reaction-networks/ae-forall-visit-ne-top.md) and the [strong Markov property of the jump chain](../../markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md) for successive return cycles.
- [Strong law for nonnegative variables of infinite mean](../../../Chemistry/chemical-kinetics/ergodic-theorem-for-complex-balanced-reaction-ne/ae-tendsto-avg-at-top-of-not-integrable.md) for cycle lengths in the null recurrent case, and the [ordinary strong law](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md) for the holding times at the chosen state.
- [Zero renewal limit for superlinear renewal times](../../../Chemistry/chemical-kinetics/ergodic-theorem-for-complex-balanced-reaction-ne/tendsto-div-zero-of-renewal.md) for the cumulative time in that state.

## Sources

- [K. Sigman, *Continuous-time Markov chains*, Columbia University lecture notes, 2009 (§1.6, §1.8 Proposition 1.1, §1.10 Proposition 1.2, §1.12 Theorem 1.1 and the M/M/1 example (22)–(25))][sigman2009ctmc] (not read; unverified).
- [I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, 2015 (§§4.2–4.3)][adanresing2015queueing] (not read; unverified).

[sigman2009ctmc]: http://www.columbia.edu/~ks20/stochastic-I/stochastic-I-CTMC.pdf
[adanresing2015queueing]: https://www.win.tue.nl/~iadan/queueing.pdf
