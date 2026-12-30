# Short-time balance of residual service in the Erlang loss system

Consider the M/G/$c$/$c$ residual service process on $S$ with integer capacity $c\ge 1$, Poisson arrival rate $\lambda>0$ and independent, identically distributed service times, independent of arrivals. Suppose the common service time $B$ is strictly positive almost surely and has finite mean $m$. Let $\pi$ be a probability vector on $\{0,\ldots,c\}$ satisfying

$$
\lambda\pi_n=\frac{n+1}{m}\pi_{n+1}\qquad(0\le n<c).
$$

Define a law $\Pi$ on $S$ by drawing $n$ with law $\pi$ and taking the multiset of $n$ independent draws from the equilibrium residual law of $B$, empty for $n=0$.

Write $P_t f(x)$ for the expectation of $f(X(t))$ starting from state $x$, and $\Pi f$ for the integral of $f$ against $\Pi$. For $a>0$ let $D_a$ consist of the measurable functions $f:S\to[0,1]$ such that

$$
|P_t f(x)-f(x)|\le at\qquad(x\in S,\ t>0).
$$

Then for each $a>0$ the change in expectation is uniformly of smaller order than the time step:

$$
\lim_{h\downarrow 0}\frac{1}{h}\sup_{f\in D_a}\left|\Pi(P_h f)-\Pi f\right|=0.
$$

## Depends on

- [Residual service process of the Erlang loss system](erlang-loss-residual-process.md)
- [Equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure.md)

## Proof depends on

- [Residual service under immediate replacement](residual-service-under-replacement.md): the comparison process with the population held fixed.
- [Density of the equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure-eq-with-den.md): the small-time completion probability.

## Sources

- S. Zachary, [*A note on insensitivity in stochastic networks*](https://arxiv.org/pdf/math/0611526v1), §2, p. 3 (Erlang rates and (1)), proof of Theorem 1, pp. 4–5, (3)–(6) and the display immediately after the argument for (6). The [arXiv listing](https://arxiv.org/abs/math/0611526v1) of 17 November 2006, read 21 December 2026, records acceptance for *Journal of Applied Probability* 44(1), March 2007.
