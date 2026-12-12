# Busy-period transform of the M/G/1 queue

In a first-come, first-served M/G/1 queue, let $P$ be the time from an arrival to an empty system until it is empty again. Arrivals are Poisson of rate $\lambda>0$; the single server works whenever there is work, and service times are independent copies of $B\ge 0$, independent of arrivals, with $0<E[B]<\infty$ and $\rho=\lambda E[B]<1$. Writing $\widetilde X(s)=E[e^{-sX}]$, the transform of $P$ satisfies $\widetilde P(s)=\widetilde B(s+\lambda-\lambda\widetilde P(s))$ for real $s\ge 0$. For $s>0$ this equation singles out one value in $[0,1]$.

## Idea

Watch the first service. Each arrival during that service brings not just its own work but also the work of its descendants. Serving one such family before the next changes who waits, not when the server first runs out of work. Each family therefore contributes a fresh busy period. This is why the unknown transform appears on both sides of the equation.

## Statements

- [Kendall–Takács equation for the busy-period transform](kendall-takacs-equation.md)
- [Decomposition of the busy period into sub-busy periods](decomposition-into-sub-busy-periods.md)
- [Uniqueness of the real transform root](unique-transform-root.md)
- [Variance of the M/G/1 busy period](busy-period-variance.md)
- [Busy-period transform with exponential service](mm1-quadratic-solution.md): the special case of exponential service, where the equation is solved explicitly.

## Related result

The [mean busy period](../expected-duration-of-an-mg1-busy-period.md) is $E[P]=E[B]/(1-\rho)$; it needs no second moment of the service time.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §7.9, pp. 73–75.
- J. Abate and W. Whitt, [“Solving probability transform functional equations for numerical inversion”](https://www.columbia.edu/~ww2040/solve.pdf), *Operations Research Letters* (1992), §1, equations (1.3)–(1.6).
