# Stationary residual service in the Erlang loss system

Consider the M/G/$c$/$c$ loss system with integer capacity $c\ge 1$ and Poisson arrival rate $\lambda>0$. Service times are independent copies of $B\ge 0$, independent of the arrivals, with $0<m=E[B]<\infty$. An atom at zero is allowed.

Let $R$ be the probability law with density $\Pr(B>r)/m$ for $r\ge 0$ and zero elsewhere. For $1\le n\le c$, let $Q_n$ be the law of the multiset of $n$ independent samples from $R$; let $Q_0$ put unit mass on the empty state. Put $\rho=\lambda m$.

The following probability measure is invariant for the residual service process $X$:

$$
\Pi=\sum_{n=0}^c \pi_n Q_n,\qquad
\pi_n=\frac{\rho^n/n!}{\sum_{k=0}^c \rho^k/k!}.
$$

That is, if $X(0)$ has law $\Pi$ independently of the subsequent arrivals and service times, then $X(t)$ has law $\Pi$ for every $t\ge 0$.

## Depends on

- [Residual service process of the Erlang loss system](erlang-loss-residual-process.md)
- [Equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure.md)
- [Erlang's loss formula](../markovian-queues/erlang-loss-formula.md): the weights $\pi_n$.

## Proof depends on

- [Mass of the equilibrium residual measure](../equilibrium-residual-service-measures/equilibrium-residual-measure-univ.md)
- [Erlang's loss formula](../markovian-queues/erlang-loss-formula.md): the balance relations at service rate $1/m$.
- [Short-time balance of residual service](erlang-loss-short-time-balance.md): the uniform estimate for strictly positive service times.
- [Thinning of a Poisson process](../../point-processes/poisson-processes/thinning-2.md): the input with zero service times removed.

## Sources

- S. Zachary, [*A note on insensitivity in stochastic networks*](https://arxiv.org/pdf/math/0611526v1), §2, pp. 2–3 (workload normalization, Erlang rates and the residual mixture), Theorem 1, (1)–(2), pp. 3–4, and its proof, pp. 4–6, including the atom at zero on p. 4. The [arXiv listing](https://arxiv.org/abs/math/0611526v1) of 17 November 2006, read 21 December 2026, records acceptance for *Journal of Applied Probability* 44(1), March 2007.
- S. Zachary and I. Ziedins, [*Loss networks*](https://arxiv.org/pdf/0903.0640v1), arXiv:0903.0640v1 (2009), §§2.1–2.2, pp. 4–5, (7)–(10) (stationary count law with general holding times and its single-resource, single-type form).
