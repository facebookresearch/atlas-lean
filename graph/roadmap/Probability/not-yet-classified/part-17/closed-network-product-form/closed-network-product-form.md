# Stationary product form for a closed queueing network

Let a nonempty finite network have one first-come, first-served queue at each station. Service
times are independent exponentials of rates $\mu_i>0$, independent of Markov routing with matrix
$P$.
With fixed population $K\ge1$, let $Q$ be the queue-length generator. If $\Lambda>0$ satisfies
$\Lambda P=\Lambda$, the weights $w(n)=\prod_i(\Lambda_i/\mu_i)^{n_i}$ on states with
$\sum_i n_i=K$ have positive sum $G$. The probability vector $\pi(n)=w(n)/G$ satisfies
$\pi Q=0$ and $\pi e^{tQ}=\pi$ for $t\ge0$. For any two distinct stations the events that each
contains the entire population cannot be independent under this law.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, [§7.6, (7.11)–(7.12) and Remarks 7.10–7.11, p. 59](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf#page=59), for the equilibrium weights, traffic equations and dependence of queue lengths.
