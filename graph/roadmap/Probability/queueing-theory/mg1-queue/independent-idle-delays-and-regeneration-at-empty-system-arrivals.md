# Independent idle delays and regeneration at empty-system arrivals

Start an M/G/1 queue with an arrival to an empty system at time zero. Further arrivals form a Poisson process of rate $\lambda>0$. Service times are independent copies of a nonnegative random variable $B$, independent of arrivals. Write $b=\mathbb E B$ and assume $0 < b < \infty$ and $\lambda b < 1$. A single server works whenever customers are present, in arrival order without interruption, with unlimited waiting space.

For $j\ge1$, let $P_j$ be the time from the $j$th arrival to an empty system until the queue next empties, and let $I_j$ be the subsequent wait for the next arrival. A zero service for the initiating customer gives $P_j=0$.

The pairs $(P_j,I_j)$ are independent and identically distributed. Within each pair $P_j$ and $I_j$ are independent, and

$$
\mathbb E P_j < \infty,\qquad I_j\sim\operatorname{Exp}(\lambda),\qquad \mathbb E I_j=1/\lambda.
$$

Here $\lambda$ is the exponential rate. Thus the arrivals to an empty system form renewal epochs $T_0=0$ and $T_j=T_{j-1}+P_j+I_j$, with almost surely positive gaps of finite mean. No second moment of $B$ is required.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Renewal processes](../../point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [Restart at the first empty departure with an unused service tail](restart-at-the-first-empty-departure-with-an-unused-service-tail.md): the fresh arrival process and unused services are jointly independent of the busy history.
- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md): the first gap after emptying is the idle delay.
- [Independent interarrival times of a Poisson process](../../point-processes/poisson-processes/i-indep-fun-interarrival.md): the remaining gaps are independent of this delay. The next cycle starts with the first unused service.
- [Mean of the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)

## Sources

The independence and renewal assertions are derived here. For busy and idle periods and the law of the idle period:

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, March 26, 2015, <https://www.win.tue.nl/~iadan/queueing.pdf>, §4.6, p. 37 (not read; unverified).
