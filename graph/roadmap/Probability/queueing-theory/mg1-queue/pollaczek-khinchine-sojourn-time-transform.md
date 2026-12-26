# Pollaczek–Khinchine formula for the sojourn time

Consider a first-come, first-served M/G/1 queue with unlimited waiting space and a single server that works whenever customers are present. Arrivals form a Poisson process of rate $\lambda>0$. Service times are independent copies of a nonnegative random variable $B$, independent of arrivals, with $0<E[B]<\infty$. Write $\rho=\lambda E[B]<1$ and $\tilde B(s)=E[e^{-sB}]$.

Let $S$ be the time from arrival to departure of a typical customer in the stationary regime, including its own service. Its Laplace–Stieltjes transform is

$$
\tilde S(s)=E[e^{-sS}]=\frac{(1-\rho)\,s\,\tilde B(s)}{\lambda\tilde B(s)+s-\lambda},\qquad s>0.
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Independent interarrival times](../../point-processes/poisson-processes/i-indep-fun-interarrival.md): independence of past and future gaps.
- [Exponential interarrival times](../../point-processes/poisson-processes/has-law-interarrival.md): law of future gaps.
- [Exponential interarrivals give a Poisson process](../../point-processes/poisson-processes/is-poisson-process-count.md): counting process after the tagged arrival.
- [Poisson arrivals during an independent time](poisson-arrivals-during-an-independent-service-time.md): generating function for arrivals during the sojourn.
- [Pollaczek–Khinchine formula for the queue length](pollaczek-khinchine-queue-length-transform.md): queue length at departures.
- [Analyticity of the complex moment generating function](../../characteristic-functions/moment-generating-function-continuity/complex-mgf-analytic-on-a-strip.md): analyticity of the service and sojourn transforms.
- [Identity theorem for analytic functions](../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md): uniqueness of analytic continuation from $(0,\lambda]$.

## Background

- For exponential service times, see [waiting and sojourn times in the M/M/1 queue](../markovian-queues/waiting-time-in-the-mm1-queue.md).

## Sources

- [I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, 2015 (§7.3, formula (7.7) and Example 7.3.1)][adan2015queueing] (not read; unverified).

[adan2015queueing]: https://www.win.tue.nl/~iadan/queueing.pdf
