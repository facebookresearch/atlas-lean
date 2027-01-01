# Pollaczek–Khinchine transform of the M/G/1 waiting time

Consider a stationary M/G/1 queue with Poisson arrival rate $\lambda>0$, unlimited waiting space and one work-conserving server serving in arrival order without interruption. Service times are independent copies of $B\ge 0$, independent of arrivals, with $0<b=E[B]<\infty$ and $\rho=\lambda b<1$. Write $W$ for a typical arriving customer's time until service begins.

Let $R$ have density $\Pr(B>t)/b$ on $t\ge 0$ and zero elsewhere. Write $\widetilde X(s)=E[e^{-sX}]$ for $X=W,B,R$. For every real $s>0$,

$$
\widetilde W(s)=\frac{(1-\rho)s}{\lambda\widetilde B(s)+s-\lambda}
=\frac{1-\rho}{1-\rho\widetilde R(s)}.
$$

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Equilibrium residual service time](residual-service-time-seen-by-a-random-arrival.md)

## Proof depends on

- [Pollaczek–Khinchine formula for the sojourn time](pollaczek-khinchine-sojourn-time-transform.md)
- [Independence of the M/G/1 wait and the arriving customer’s service](waiting-time-independent-of-own-service.md)
- [Laplace–Stieltjes transform of the equilibrium residual time](equilibrium-residual-time-transform.md)

## Related results

- [Pollaczek–Khinchine mean waiting time](../lindley-recursion/pollaczek-khinchine-mean-value-formula.md): with $E[B^2]<\infty$, the negative right derivative at zero gives $E[W]=\rho E[R]/(1-\rho)$.
- [Geometric sum representation of the M/G/1 waiting time](geometric-sum-of-residual-service-times.md)

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology lecture notes, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.4, equations (7.8)–(7.9), and §7.8, equation (7.17) with the display before it.
