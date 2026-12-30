# Geometric excess above the busy-server threshold in the M/M/s queue

Let $s$ be a positive integer, let $\mu>0$ and $0\le\lambda<s\mu$ be the per-server service rate and arrival rate, and put $\rho=\lambda/(s\mu)$. Let $N$ have the M/M/s balance distribution, with $\pi_n=\Pr(N=n)$ for every integer $n\ge 0$. For every integer $m\ge 0$,

$$
\Pr(N\ge s+m)=\frac{\pi_s\rho^m}{1-\rho},
$$

with $\rho^0=1$ including when $\rho=0$. If $\lambda>0$, the event $N\ge s$ has positive probability. Conditional on that event, the number waiting $L_q=\max\{N-s,0\}$ has probabilities and mean

$$
\Pr(L_q=j\mid N\ge s)=(1-\rho)\rho^j\quad\text{for every integer }j\ge 0,
\qquad
\mathbb E[L_q\mid N\ge s]=\frac{\rho}{1-\rho}.
$$

If $\lambda=0$, all the displayed tail probabilities are zero and the conditional law is not asserted.

## Depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): defines the probability law of $N$.

## Proof depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): above the busy-server threshold, $\pi_{s+j}=\pi_s\rho^j$. The geometric series gives the tail, and summing the positive-index tails of the conditional law gives its mean.

## Sources

- Ivo Adan and Jacques Resing, *Queueing Systems* (Eindhoven University of Technology lecture notes, 2015), <https://iadan.win.tue.nl/queueing.pdf>, §5.1, the geometric balance tail preceding equation (5.1), and §5.2, the geometric mean calculation in equation (5.2), p. 44.
