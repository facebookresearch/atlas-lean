# Busy and idle periods as renewal cycles in an M/G/1 queue

Start an M/G/1 queue with an arrival to an empty system at time zero. Further arrivals follow a Poisson process of rate $\lambda>0$. One server works whenever work is present, serving customers in arrival order without interruption, with unlimited waiting space. Service times are independent copies of $B\ge0$, independent of arrivals. Write $b=E[B]$, where $0<b<\infty$, and assume $\rho=\lambda b<1$.

From each arrival to an empty system, let $P_j$ be the time until the system next empties and $I_j$ the subsequent wait for the next arrival, numbering cycles by $j=1,2,\ldots$. An initiating customer with zero service gives $P_j=0$.

The pairs $(P_j,I_j)$ are independent and identically distributed. Within each pair the two lengths are independent, $E[P_j]<\infty$, and $I_j$ has the exponential law of rate $\lambda$, with mean $1/\lambda$. Thus the successive arrivals to an empty system form renewal epochs starting at zero, with positive gaps $P_j+I_j$ of finite mean.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Renewal processes](../../point-processes/renewal-processes/renewal-processes.md)

## Proof depends on

- [The embedded Markov chain of the M/G/1 queue](the-embedded-markov-chain-of-the-mg1-queue.md)
- [Positive recurrence of the M/G/1 departure chain](departure-chain-stability/positive-recurrence-and-empty-state-of-the-mg1-departure-chain.md)
- [Integrability of a stopped sum](../../martingales/wald-s-equations/wald-s-equation/wald-integrable-stopped-sum.md)
- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md)
- [Independence of Poisson interarrival times](../../point-processes/poisson-processes/i-indep-fun-interarrival.md)
- [Mean of the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)

## Expansion

A good expansion states:

- the number of customers served in the first busy period is the first positive return time to $0$ of the departure chain started at $0$, and its mean is finite;
- the first busy period is a sum of service times stopped at this number, and its mean is finite;
- given the first busy period, the arrivals after its end and the service times not yet used have their original joint law and are independent of the past;
- the same holds after the next arrival, which starts the second cycle.

## Sources

The statement is derived here. The reference describes busy and idle periods and the law of the idle period.

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, March 26, 2015, <https://www.win.tue.nl/~iadan/queueing.pdf>, §4.6, p. 37 (not read; unverified).
