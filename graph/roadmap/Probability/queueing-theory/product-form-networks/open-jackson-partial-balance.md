# Partial balance of Jackson product weights without immediate feedback

Consider an open Jackson network with single servers, restricted to $p_{ii}=0$ for every station $i$. Let $\Lambda$ be a positive traffic solution and assume $\rho_i=\Lambda_i/\mu_i<1$ for every $i$. Let $q(n,m)$ be the queue-length transition rates for $n\ne m$ and $\pi$ the Jackson product weights. For each $n\in\mathbb Z_{\ge0}^N$ and station $i$ with $n_i>0$, departures from station $i$ out of $n$ balance arrivals at station $i$ into $n$:

$$
\begin{aligned}
\pi(n)\Big[q(n,n-e_i)+\sum_{j\ne i}q(n,n-e_i+e_j)\Big]
={}&\pi(n-e_i)q(n-e_i,n)\\
&+\sum_{j\ne i}\pi(n-e_i+e_j)q(n-e_i+e_j,n).
\end{aligned}
$$

Here the sums run over the stations other than $i$. If $n_i=0$, both groups of transitions are absent. The exterior has its own balance, for every $n\in\mathbb Z_{\ge0}^N$:

$$
\pi(n)\sum_{i=1}^N q(n,n+e_i)=\sum_{i=1}^N\pi(n+e_i)q(n+e_i,n).
$$

## Depends on

- [Queue-length chain of an open Jackson network](open-jackson-queue-length-chain.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md): the station equations enter the station balances, and their sum enters the exterior balance.
- [Product weights for an open Jackson network](open-jackson-product-weights.md)

## Proof depends on

- [Balance distribution of the M/M/1 queue](../markovian-queues/mm1-balance-distribution.md): the adjacent-state identity of each geometric factor, with the total arrival rate used as the birth rate.

## Expansion

Link the total-flow identity obtained by summing the traffic equations and the lift of the adjacent-state identities from one factor to the network weights. Keep the exterior balance separate from each station's balance.

- Prove that summing the traffic equations $\Lambda_i=\lambda_i+\sum_{j\ne i}\Lambda_jp_{ji}$ over the stations gives the total-flow identity $\sum_{i=1}^N\lambda_i=\sum_{i=1}^N\Lambda_ip_{i0}$, where $p_{i0}=1-\sum_{j\ne i}p_{ij}$ (Kelly, 1979, Section 2.4, p. 50, proof of Theorem 2.4).
- Prove that, after substituting the product weights and dividing by $\pi(n)$, the exterior balance at $n$ reduces to the total-flow identity $\sum_i\lambda_i=\sum_i\Lambda_ip_{i0}$ (stated without proof in Kelly, 1979, Section 2.4, p. 50, proof of Theorem 2.4).
- Prove that, after substituting the product weights and dividing by $\pi(n)$, the balance of station $i$ at $n$ with $n_i>0$ reduces to the traffic equation $\Lambda_i=\lambda_i+\sum_{j\ne i}\Lambda_jp_{ji}$ (stated without proof in Kelly, 1979, Section 2.4, p. 50, proof of Theorem 2.4).

## Sources

- F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley (1979), [author's copy, p. 40 and §2.4, pp. 48–50 and 54, equations (2.8)–(2.10) and the proof of Theorem 2.4](https://www.statslab.cam.ac.uk/~fpk1/BOOKS/book/ch2.pdf): the restriction to zero diagonal and the station and exterior partial balances, here with a constant service rate whenever a single server is busy. The absent-transition convention is stated with equation (2.5), p. 42.
