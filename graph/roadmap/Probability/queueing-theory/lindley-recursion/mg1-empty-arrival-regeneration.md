# Regeneration at empty-system arrivals in the M/G/1 queue

Consider a work-conserving, first-come, first-served M/G/1 queue with Poisson arrivals of rate $\lambda>0$. Service times are independent, identically distributed copies of a nonnegative random variable $B$, independent of the arrival process. Suppose $\rho=\lambda E[B]<1$.

Start with an arrival to an empty system at time $T_0=0$. For $j\ge1$, let $T_j$ be the next arrival after $T_{j-1}$ that finds the system empty immediately before its arrival. The queue's successive cycles on $[T_{j-1},T_j)$ are independent and identically distributed, including their lengths and the queue evolution within them.

The cycle includes the idle interval after its busy part, up to the next arrival. Service times of length zero are allowed; if $B=0$ almost surely, these cycles are the Poisson interarrival intervals. No second service moment is assumed here.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Sources

- R. G. Gallager, [*Discrete Stochastic Processes*, Chapter 4](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf), MIT 6.262 (2011), §4.5.3, Example 4.5.3, pp. 180–183: Lindley's recursion, the stopping-trial argument, and regeneration at arrivals to an empty system; nonnegative service times are allowed in the queue definition.
- M. Vlasiou, [“Regenerative Processes”](https://arxiv.org/pdf/1404.5603v1), fixed version arXiv:1404.5603v1, Definition 1 and Example 2, pp. 2 and 4: the regenerative single-server queue with general service laws and load below one.
- K. Sigman, [*Regenerative Processes*](https://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RP.pdf), 2009, §1, p. 1: independent cycles and positive recurrence.
