# Residual service law conditional on a busy arrival

Consider a stationary first-come, first-served M/G/1 queue with Poisson arrivals of rate $\lambda>0$. Its nonnegative service times are i.i.d. copies of $B$, independent of the arrival process. Suppose $0<E[B]$, $E[B^2]<\infty$, and $\lambda E[B]<1$. Let $H$ be the event that a typical arrival finds the server busy just before it arrives, and let $R$ be the time remaining in that service on $H$. Its conditional law is the equilibrium residual measure of the service law: for $x\ge 0$,

$$
\Pr(R\le x\mid H)=\frac{1}{E[B]}\int_0^x \Pr(B>u)\,du.
$$

In particular, $E[R\mid H]=E[B^2]/(2E[B])$. This is a mean over **busy arrivals**, not over all arrivals with the residual set to zero when idle.

## Proof

During a service of length $b$, the server spends $\min(b,x)$ units of busy time with at most $x$ units left. Thus the fraction of busy time with residual at most $x$ is $E[\min(B,x)]/E[B]$. This is the renewal occupation formula on the clock that runs only while the server is busy: services of length zero contribute nothing to either duration. Writing $E[\min(B,x)]=\int_0^x\Pr(B>u)\,du$ gives the equilibrium residual law without assuming a service density. PASTA transfers both the busy fraction and the fraction busy with residual at most $x$ to pre-arrival observations. Taking their ratio gives the conditional law; its first moment is the $n=1$ case of the equilibrium residual moment formula.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure.md)

## Proof depends on

- [Time-average laws of excess and age](../../point-processes/renewal-age-and-excess/time-average-excess-and-age-laws.md)
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md)
- [Moments of the equilibrium residual measure](../equilibrium-residual-service-measures/lintegral-pow-equilibrium-residual-measu.md)

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), Eindhoven University of Technology (2015), §§7.6–7.7, pp. 70–71: (7.15) and the busy-arrival derivation of the residual density.
- R. G. Gallager, [*Discrete Stochastic Processes*, Chapter 4](https://ocw.mit.edu/courses/6-262-discrete-stochastic-processes-spring-2011/931ffa0940899c27f34b71ad64fd2bb0_MIT6_262S11_chap04.pdf), MIT 6.262 (2011), §4.4, (4.27)–(4.28) (residual distribution by occupation time), and §§4.5.4–4.5.5, (4.45), Figure 4.16 and (4.48) (busy fraction and residual service with idle periods included).
