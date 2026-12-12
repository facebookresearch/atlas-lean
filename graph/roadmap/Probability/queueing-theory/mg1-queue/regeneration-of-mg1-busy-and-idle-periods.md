# Regeneration of busy and idle periods in the M/G/1 queue

Consider a work-conserving, first-come first-served single-server queue with
[Poisson arrivals](../../point-processes/poisson-processes/is-poisson-process.md)
of rate $\lambda>0$. Successive customers have independent service times with
the law of a nonnegative random variable $B$, independent of the arrivals.
Assume $0<\mathbb E[B]<\infty$ and $\rho=\lambda\mathbb E[B]<1$.

Start with an empty queue. A cycle begins at an arrival that finds it empty.
Its busy period $D_j$ ends when the system is next empty, and its idle period
$I_j$ lasts until the next arrival. The pairs $(D_j,I_j)$ are independent and
identically distributed, $I_j$ is exponential of rate $\lambda$ and independent
of $D_j$, and both durations have finite mean. In particular, successive
beginning times form a renewal process if the first beginning time is taken
as time zero. If the first service ends instantly and there is no other
customer, the busy period has length zero.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Renewal processes](../../point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [The embedded Markov chain of the M/G/1 queue](the-embedded-markov-chain-of-the-mg1-queue.md)
- [Poisson arrivals during an independent service time](poisson-arrivals-during-an-independent-service-time.md)

## Proof

Start a busy period with one customer. If $K$ is the number served before the
queue empties, the departure-epoch balance stopped at the empty queue is

$$
Q_{n\wedge K}=1+\sum_{i=1}^{n}\mathbf 1_{\{K\ge i\}}(A_i-1),
$$

where $A_i$ counts arrivals during service $i$. The event $K\ge i$ is decided
by the earlier departures. In the embedded recursion the next service can be
revealed only when it starts (the service order does not use its duration),
so that the fresh arrival count has conditional mean $\lambda\mathbb E[B]=\rho$.
Taking expectations and using $Q_{n\wedge K}\ge0$ shows
$\mathbb E[n\wedge K]\le 1/(1-\rho)$. Monotone convergence gives finite
$\mathbb E[K]$, hence $K<\infty$ almost surely. The same independence of the
next service duration gives, by summing nonnegative terms,
$\mathbb E[\sum_{i=1}^{K}B_i]=\mathbb E[B]\mathbb E[K]<\infty$.

When the queue empties, no customer or residual service remains. That time is
determined by the arrivals and service marks observed up to it. The Poisson
strong Markov property and the independent marks give a fresh marked arrival
process after that time, independent of the preceding queue history. Its first
arrival has an exponential waiting time and an independent service mark; the
subsequent increments and marks are independent of that wait. Thus the idle
period is independent of the preceding busy period, and the next busy period
starts with the same law and fresh inputs. Iterating at empty epochs gives the
claimed independence and renewal structure.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), §§4.6 and 4.6.1, pp. 37–38, for the cycle and exponential idle period; §7.2 for the embedded chain; §7.9, p. 73, for the M/G/1 busy period.
