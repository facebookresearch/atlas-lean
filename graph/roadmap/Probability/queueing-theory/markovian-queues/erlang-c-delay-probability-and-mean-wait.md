# The Erlang-C delay probability and the mean wait in the M/M/s queue

Consider an M/M/s queue with a single unlimited waiting line and a positive integer number $s$ of identical servers. Arrivals form a Poisson process of rate $\lambda\ge 0$. Service times are independent exponentials of rate $\mu>0$, independent of the arrivals. Service is first-come, first-served, and no server is left idle while a customer is waiting. Assume $\lambda<s\mu$, and write $a=\lambda/\mu$ and $\rho=\lambda/(s\mu)$.

Let $N$ be the number of customers in the system at a stationary time, including those in service, with probabilities $\pi_n=\Pr(N=n)$ for integers $n\ge 0$. Let $L_q=\max\{N-s,0\}$ be the number waiting, excluding those in service. The stationary probability that all servers are busy is

$$
\Pi_W=\Pr(N\ge s)=\sum_{n=s}^{\infty}\pi_n
=\frac{a^s/[s!(1-\rho)]}{\displaystyle\sum_{k=0}^{s-1}a^k/k!+a^s/[s!(1-\rho)]},
$$

where $a^0=1$ also at $a=0$. The stationary mean number waiting is

$$
\mathbb E[L_q]=\Pi_W\frac{\rho}{1-\rho}.
$$

If $\lambda>0$, let $W$ be the time from arrival to the start of service under the stationary arrival law, with probability $\Pr_{\rm arr}$ and expectation $\mathbb E_{\rm arr}$. Then

$$
\Pr_{\rm arr}(W>0)=\Pi_W,
\qquad
\mathbb E_{\rm arr}[W]=\frac{\mathbb E[L_q]}{\lambda}=\frac{\Pi_W}{s\mu-\lambda}.
$$

From any fixed finite initial customer count, the fraction of arrivals by time $T$ that must wait converges almost surely to $\Pi_W$ as $T\to\infty$. If $\lambda=0$, the stationary system is empty, so $\Pi_W$ and $\mathbb E[L_q]$ are zero; there is no arrival-indexed probability or mean wait in that case.

## Depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): specifies the probabilities $\pi_n$.
- [Equilibrium and occupation averages of the M/M/s queue](mms-equilibrium-occupation-averages.md): identifies the balance distribution with the stationary law of the customer-count process.
- [Mean wait given the arriving customer’s state in the M/M/s queue](mms-mean-wait-given-arrival-state.md): defines the stationary arrival law and the wait to the start of service.

## Proof depends on

- [Balance distribution of the M/M/s queue](mms-balance-distribution.md): supplies the normalized mass at $s$.
- [Geometric excess above the busy-server threshold in the M/M/s queue](mms-geometric-excess-above-server-count.md): sums the all-busy mass and gives the conditional mean number waiting when all servers are busy.
- [Equilibrium and occupation averages of the M/M/s queue](mms-equilibrium-occupation-averages.md): identifies the limiting all-busy time fraction and the limiting time average of the number waiting.
- [Poisson arrivals see time averages](../poisson-arrivals-see-time-averages.md): identifies the prearrival state law and the limiting fraction of arrivals finding all servers busy. An arrival must wait exactly when it finds all servers busy.
- [Mean wait given the arriving customer’s state in the M/M/s queue](mms-mean-wait-given-arrival-state.md): together with the prearrival state law and the finite stationary mean queue length, gives integrability of the wait.
- [Little's law](../littles-law/littles-law.md): applied to the waiting line, with every arrival counted and immediate service contributing a wait of zero.

## Remarks

The notes write $c$ for the number of servers and $p_n$ for the equilibrium probabilities. The [Halfin–Whitt limit](halfin-whitt-limit-for-integer-server-numbers.md) is a separate asymptotic result.

## Sources

- Ivo Adan and Jacques Resing, *Queueing Systems* (Eindhoven University of Technology lecture notes, 2015), <https://iadan.win.tue.nl/queueing.pdf>, §5.1, equation (5.1), and §5.2, equations (5.2)–(5.3), p. 44; §§3.4–3.5 for Little's law and PASTA.
