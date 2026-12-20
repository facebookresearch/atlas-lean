# Pollaczek–Khinchine formula for the sojourn time

Consider a first-come, first-served M/G/1 queue with unlimited waiting space and a single server that works whenever customers are present. Arrivals form a Poisson process of rate $\lambda>0$. Service times are independent copies of a nonnegative random variable $B$, independent of arrivals, with $0<E[B]<\infty$. Write $\rho=\lambda E[B]<1$ and $\tilde B(s)=E[e^{-sB}]$.

Let $S$ be the time from arrival to departure of a typical customer in the stationary regime, including its own service. Its Laplace–Stieltjes transform is

$$
\tilde S(s)=E[e^{-sS}]=\frac{(1-\rho)\,s\,\tilde B(s)}{\lambda\tilde B(s)+s-\lambda},\qquad s>0.
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Independent interarrival times](../../point-processes/poisson-processes/i-indep-fun-interarrival.md): the gaps following the tagged arrival are independent of earlier gaps. Together with independence of service times from arrivals, this separates the future gaps from $S$, the work found on arrival plus the customer's own service time.
- [Exponential interarrival times](../../point-processes/poisson-processes/has-law-interarrival.md): each future gap has rate $\lambda$.
- [Exponential interarrivals give a Poisson process](../../point-processes/poisson-processes/is-poisson-process-count.md): count arrivals starting just after the tagged arrival.
- [Poisson arrivals during an independent time](poisson-arrivals-during-an-independent-service-time.md): under first-come, first-served service, precisely the arrivals during $S$ are left behind at the tagged departure, with count generating function $\tilde S(\lambda-\lambda z)$.
- [Pollaczek–Khinchine formula for the queue length](pollaczek-khinchine-queue-length-transform.md): the departure generating function at $0\le z<1$ gives the formula for $s=\lambda(1-z)\in(0,\lambda]$.
- [Analyticity of the complex moment generating function](../../characteristic-functions/moment-generating-function-continuity/complex-mgf-analytic-on-a-strip.md): evaluate at $-s$ for $X=B$ and $X=S$. In both cases $|e^{-sX}|\le 1$ for $\operatorname{Re}s>0$.
- [Identity theorem for analytic functions](../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md): extend the equality of $(\lambda\tilde B(s)+s-\lambda)\tilde S(s)$ and $(1-\rho)s\tilde B(s)$ from $(0,\lambda]$ to the right half-plane, using the accumulation point $\lambda/2$. The latter product is positive for real $s>0$, so division there is valid.

## Background

- For exponential service times, see [waiting and sojourn times in the M/M/1 queue](../markovian-queues/waiting-time-in-the-mm1-queue.md).

## Sources

- [I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, 2015 (§7.3, formula (7.7) and Example 7.3.1)][adan2015queueing] (not read; unverified).

[adan2015queueing]: https://www.win.tue.nl/~iadan/queueing.pdf
