# Equilibrium and occupation averages of the M/M/s queue

Let $s$ be a positive integer, let $\mu>0$, and assume $0\le\lambda<s\mu$. Let $N(t)$, for real time $t\ge 0$, be the continuous-time birth–death chain counting all customers in an M/M/s queue with unlimited waiting room. In state $n$, for an integer $n\ge 0$, its upward rate is $\lambda$; for $n\ge 1$ its downward rate is $\min\{n,s\}\mu$, and no downward jump is possible at zero. Write $\pi_n$ for the mass at $n$ in the normalized M/M/s balance distribution. This distribution is the unique stationary law of $N$.

From any fixed initial state $N(0)=x$ with $x$ a nonnegative integer, the following limits hold almost surely, where $\mathbf 1$ denotes the indicator of the indicated event:

$$
\lim_{T\to\infty}\frac{1}{T}\int_0^T\mathbf 1_{\{N(t)\ge s\}}\,dt=\sum_{n=s}^{\infty}\pi_n,
\qquad
\lim_{T\to\infty}\frac{1}{T}\int_0^T\max\{N(t)-s,0\}\,dt=\sum_{n=s}^{\infty}(n-s)\pi_n<\infty.
$$

For $\lambda>0$ the chain is irreducible and positive recurrent. For $\lambda=0$ it is absorbed at zero in finite time almost surely, and both limiting averages are zero.

## Depends on

- [M/M/s death rate](mms-death-rate.md): specifies the downward rate of the customer-count process.
- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): specifies the candidate stationary masses.

## Proof depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): adjacent detailed balance makes the normalized law invariant. The total rate is bounded by $\lambda+s\mu$, so uniformization transfers invariance to the continuous-time chain without an explosion condition left to check.
- [Geometric excess above the busy-server threshold in the M/M/s queue](mms-geometric-excess-above-server-count.md): makes the number waiting integrable under the balance law.

## Remarks

For positive arrival rate, irreducibility and the invariant probability give positive recurrence and uniqueness. The countable-state Markov-chain ergodic theorem then applies to the bounded all-busy indicator and the integrable number waiting. With no arrivals, a finite initial population needs only finitely many service completions to reach the absorbing state, each with an almost-surely finite holding time.

## Sources

- Ivo Adan and Jacques Resing, *Queueing Systems* (Eindhoven University of Technology lecture notes, 2015), <https://iadan.win.tue.nl/queueing.pdf>, §3.3, pp. 25–26, for the time-average interpretation of equilibrium measures, and §5.1, Figure 5.1 and the adjacent balance equations, pp. 43–44, for the M/M/s specialization.
