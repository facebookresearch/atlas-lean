# Expected duration of an M/G/1 busy period

Start an M/G/1 queue with an arrival to an empty system at time zero. Further arrivals follow a Poisson process of rate $\lambda>0$. One server works whenever work is present, serving customers in arrival order without interruption, with unlimited waiting space. Service times are independent copies of $B\ge0$, independent of arrivals. Write $b=E[B]$, where $0<b<\infty$, and assume $\rho=\lambda b<1$.

Let $P$ be the time from the initial arrival until the system is empty again, taking $P=0$ if the first service takes no time. Then

$$
E[P]=\frac{b}{1-\rho}.
$$

For exponential service of rate $\mu>\lambda$, this is $(1/\mu)/(1-\lambda/\mu)$. The general formula needs no second moment of $B$.

## Expansion

A good expansion states that $E[P]$ is finite and solves $x/(x+1/\lambda)=\rho$, and that $b/(1-\rho)$ is the only solution $x\ge0$ of this equation.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Long-run busy fraction of an M/G/1 queue](busy-fraction-of-the-mg1-queue.md)
- [Mean of the exponential law](../../distributions/continuous/exponential-laws-hypoexponential-sums-competing-clocks/exponential-distribution/integral-id-exp-measure.md)

## Sources

The theorem is derived here from the busy fraction. The reference states the formula.

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, March 26, 2015, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.9, formula (7.18), p. 73, and §4.6.1, p. 38, for exponential service (not read; unverified).
