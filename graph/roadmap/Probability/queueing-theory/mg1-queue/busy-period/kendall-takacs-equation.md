# Kendall–Takács equation for the busy-period transform

Consider a first-come, first-served M/G/1 queue with Poisson arrival rate $\lambda>0$ and one work-conserving server. The service times are independent copies of a nonnegative random variable $B$, independent of arrivals, with $0<E[B]<\infty$ and $\rho=\lambda E[B]<1$. Let $P$ be the time from an arrival finding the queue empty until the system next empties. Write $\widetilde X(s)=E[e^{-sX}]$ for the Laplace–Stieltjes transform of $X$. For every real $s\ge 0$,

$$
\widetilde P(s)=\widetilde B\bigl(s+\lambda-\lambda\widetilde P(s)\bigr).
$$

At $s=0$ the transform is $1$. For $s>0$, $\widetilde P(s)$ is the unique solution $x\in[0,1]$ of $x=\widetilde B(s+\lambda-\lambda x)$.

## Proof idea

Given a first service of length $t$ and $n$ arrivals during it, the branching decomposition gives the conditional transform $e^{-st}\widetilde P(s)^n$. Averaging over the Poisson count replaces the power by $\exp\{\lambda t(\widetilde P(s)-1)\}$. Averaging over $t$ now gives the service-time transform at $s+\lambda-\lambda\widetilde P(s)$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Decomposition of the busy period into sub-busy periods](decomposition-into-sub-busy-periods.md)
- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)
- [Uniqueness of the real transform root](unique-transform-root.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §§2.3 and 7.9, pp. 12 and 73–74, relation (7.19) and equation (7.20).
- J. Abate and W. Whitt, [“Solving probability transform functional equations for numerical inversion”](https://www.columbia.edu/~ww2040/solve.pdf), *Operations Research Letters* (1992), §1, equations (1.3)–(1.6) and the fixed-point characterization following (1.6).
