# Variance of the M/G/1 busy period

Consider a first-come, first-served M/G/1 queue with one work-conserving server and Poisson arrivals of rate $\lambda>0$. The service times are i.i.d. copies of $B\ge 0$, independent of arrivals. Assume $m=E[B]>0$, $\rho=\lambda m<1$, and $E[B^2]<\infty$. Let $P$ be the busy period begun by one arrival to an empty queue. Its length has variance

$$
\operatorname{Var}(P)=\frac{E[B^2]}{(1-\rho)^3}-\frac{m^2}{(1-\rho)^2}.
$$

The distinction between the raw second moment and the variance matters here. Differentiating the busy-period transform twice at zero from the right gives $E[P^2]=E[B^2]/(1-\rho)^3$. To obtain the variance, subtract the square of the [mean busy period](../expected-duration-of-an-mg1-busy-period.md), $E[P]=m/(1-\rho)$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Kendall–Takács equation for the busy-period transform](kendall-takacs-equation.md)
- [Moments from generating functions and Laplace–Stieltjes transforms](../moments-from-generating-functions-and-laplace-stieltjes-transforms.md)
- [Expected duration of an M/G/1 busy period](../expected-duration-of-an-mg1-busy-period.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §7.9, pp. 74–75, equations (7.21)–(7.23) for the mean, second moment and squared coefficient of variation.
