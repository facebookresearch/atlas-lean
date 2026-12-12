# Pollaczek–Khinchine formula for the waiting time

Consider a stationary first-come first-served M/G/1 queue with Poisson arrivals of rate $\lambda>0$. The service requirements are independent, identically distributed copies of a nonnegative random variable $B$, independent of arrivals, with $0<\mathbb E B<\infty$. Write $\rho=\lambda\mathbb E B<1$. Let $W$ be the wait before service of a stationary arrival and $R$ a random variable with the equilibrium residual density $\mathbb P(B>t)/\mathbb E B$ for $t\ge0$. For a nonnegative random variable $X$, write $\widetilde X(s)=\mathbb E[e^{-sX}]$. For $s>0$,

$$
\widetilde W(s)=\frac{(1-\rho)s}{\lambda\widetilde B(s)+s-\lambda}
=\frac{1-\rho}{1-\rho\widetilde R(s)}.
$$

Equivalently, $W$ has the law of $R_1+\cdots+R_K$, where the $R_i$ are independent copies of $R$, independent of the count $K$, and $\mathbb P(K=k)=(1-\rho)\rho^k$ for $k=0,1,\ldots$. The sum is zero when $K=0$. The mean waiting time is $\rho\mathbb E R/(1-\rho)$, with extended means understood if the second service moment is infinite.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): the arrivals in the M/G/1 model.
- [Transform of the equilibrium residual service time](equilibrium-residual-service-transform.md): $\widetilde R$ and the equilibrium residual density.

## Proof depends on

- [FCFS waiting time is independent of own service](fcfs-wait-is-independent-of-own-service.md): the tagged sojourn transform is $\widetilde W\widetilde B$.
- [Pollaczek–Khinchine formula for the sojourn time](pollaczek-khinchine-formula-for-the-sojourn-time.md): the transform of the full sojourn time.

## Proof

The transform $\widetilde B(s)$ is strictly positive, so divide the sojourn transform by it to obtain the first expression. The residual transform gives

$$
\lambda\widetilde B(s)+s-\lambda=s(1-\rho\widetilde R(s)).
$$

The right-hand side is positive because $s>0$ and $0\le\widetilde R(s)\le1$. The transform of the independent sum with $K=k$ is $\widetilde R(s)^k$, including the empty sum. Averaging over the count gives the same transform by the geometric series, so uniqueness of the Laplace–Stieltjes transform on the nonnegative real line identifies the waiting-time law. Taking expectations of the nonnegative summands with indicators $\mathbf{1}_{\{K\ge i\}}$ gives $\mathbb E R\sum_{i\ge1}\rho^i=\rho\mathbb E R/(1-\rho)$, without differentiating a transform at an infinite moment. In the finite-moment case this is the [Pollaczek–Khinchine mean waiting time](../lindley-recursion/pollaczek-khinchine-mean-value-formula.md) recovered by differentiation at zero.

## Sources

- I. Adan and J. Resing, *Queueing Systems*, Eindhoven University of Technology, March 26, 2015 edition, <https://www.win.tue.nl/~iadan/queueing.pdf>, §7.4, p. 68, (7.8)–(7.9) for the wait transform, and §7.8, p. 72, (7.17) and the following mean formula.
- R. E. Gaunt and N. Walton, “Stein's Method for the Single Server Queue in Heavy Traffic,” *Statistics & Probability Letters*, <https://doi.org/10.1016/j.spl.2019.108566>, [accepted author manuscript](https://pure.manchester.ac.uk/ws/files/118977670/stein_queue_SPL.pdf), §4, manuscript p. 8, recalls the independent geometric sum of residual service times. The representation here follows from the exact transform, without the extra moment assumptions used there for heavy-traffic approximation bounds.
