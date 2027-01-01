# Long-run busy fraction of an M/G/1 queue

Start an M/G/1 queue with an arrival to an empty system at time zero. Further arrivals follow a Poisson process of rate $\lambda>0$. One server works whenever work is present, serving customers in arrival order without interruption, with unlimited waiting space. Service times are independent copies of $B\ge0$, independent of arrivals. Write $b=E[B]$, where $0<b<\infty$, and assume $\rho=\lambda b<1$.

Let $A(t)$ be the total time spent serving customers in $[0,t]$. Let $P$ be the length of the first busy period, from the initial arrival until the system empties, with $P=0$ for zero initial service. Then almost surely

$$
\lim_{t\to\infty}\frac{A(t)}{t}=\frac{E[P]}{E[P]+1/\lambda}=\rho.
$$

## Expansion

A good expansion states:

- the time spent serving up to time $t$ is a renewal reward, with reward $P_j$ for the $j$-th cycle and a partial reward between $0$ and $P_j$;
- the time spent serving up to the end of a cycle is the sum of the service times of the customers who arrived before that time;
- the limit of this sum divided by the time is $\rho$, by the limits of the number of arrivals per unit of time and of the mean service time.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Independent idle delays and regeneration at empty-system arrivals](independent-idle-delays-and-regeneration-at-empty-system-arrivals.md)
- [Renewal-reward theorem](../../point-processes/renewal-processes/renewal-reward-theorem.md)
- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md)
- [Independence of Poisson interarrival times](../../point-processes/poisson-processes/i-indep-fun-interarrival.md)
- [Mean of the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)
- [Elementary renewal theorem](../../point-processes/renewal-processes/elementary-renewal-theorem.md)
- [Strong law of large numbers](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Sources

The theorem is derived here. The reference gives the load as the fraction of time the server works, and the busy fraction in terms of the mean busy period.

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, March 26, 2015, <https://www.win.tue.nl/~iadan/queueing.pdf>, §3.2, p. 25, and §4.6.1, p. 38 (not read; unverified).
