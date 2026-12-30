# Independence of the M/G/1 wait and the arriving customer’s service

Consider a stationary M/G/1 queue with Poisson arrival rate $\lambda>0$, unlimited waiting space and one work-conserving server serving in arrival order without interruption. Service times are independent copies of $B\ge 0$, independent of arrivals, with $0<b=E[B]<\infty$ and $\rho=\lambda b<1$. Write $W$ for a typical arriving customer's time until service begins.

Let $B_0$ be that customer's own service requirement. Then $W$ and $B_0$ are independent. Its sojourn time $S$, measured from arrival to departure, is $W+B_0$, so for every real $s\ge 0$,

$$
E[e^{-sS}]=E[e^{-sW}]\,E[e^{-sB}].
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Independence of Poisson interarrival times](../../point-processes/poisson-processes/i-indep-fun-interarrival.md)
- [Exponential interarrival times of a Poisson process](../../point-processes/poisson-processes/has-law-interarrival.md)
- [Stationary workload for stationary ergodic increments](../lindley-recursion/loynes-stationary-workload-for-ergodic-increments.md)
- [Moments from generating functions and Laplace–Stieltjes transforms](moments-from-generating-functions-and-laplace-stieltjes-transforms.md)

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.4, equations (7.8)–(7.9).
