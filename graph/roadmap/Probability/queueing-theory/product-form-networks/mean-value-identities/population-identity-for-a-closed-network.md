# Population identity for a closed queueing network

Consider a single-class closed network of $N\ge 1$ single-server FCFS stations with independent exponential service times of rates $\mu_i>0$, as in the [Gordon–Newell product form](../stationary-product-form-for-a-closed-queueing-network.md). Fix a strictly positive solution $\lambda$ of the closed traffic equations and, at each population $K\ge1$, use the stationary product-form law with weights $\lambda_i/\mu_i$ from that same solution. A service completion ends one visit; a customer routed back to the same station starts a new visit there.

Let $L_j(K)$ be the stationary mean number of customers at station $j$, $X_j(K)$ its stationary visit throughput, the rate of service completions at station $j$, and $S_j(K)$ the mean time in the station for a visit sampled at its arrival epochs, including service. Then for every $K\ge 1$ and every station $i$,

$$
K=\sum_{j=1}^N L_j(K)=X_i(K)\sum_{j=1}^N \frac{\lambda_j}{\lambda_i}\,S_j(K),
\qquad\text{so}\qquad
X_i(K)=\frac{K}{\sum_{j=1}^N (\lambda_j/\lambda_i)\,S_j(K)}.
$$

## Depends on

- [Stationary product form for a closed queueing network](../stationary-product-form-for-a-closed-queueing-network.md): the network and the stationary law associated with the chosen traffic solution.

## Proof depends on

- [Little's law at a station of a closed queueing network](station-littles-law-in-a-closed-network.md): $L_j(K)=X_j(K)S_j(K)$ at each station.
- [Visit-throughput ratios in a closed queueing network](visit-throughput-ratios-in-a-closed-network.md): $X_j(K)=(\lambda_j/\lambda_i)X_i(K)$.

## Sources

- M. Reiser and S. S. Lavenberg, [*Mean-value analysis of closed multichain queuing networks*](https://doi.org/10.1145/322186.322195), *Journal of the ACM* 27(2) (1980), 313–322: equation (3.3), p. 318, Little's equation for a chain observed from its marked center, $\lambda_r=K_r/\sum_{l\in S(r)}\theta_{r,l}w_{r,l}$, where the mean time between successive visits to the marked center is the sum over centers of the mean number of visits times the mean waiting time per visit.
- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology, January 5, 2017, [§7.8, equations (7.20)–(7.21), pp. 62–63](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf): Little's formula for all $N$ queues and the resulting throughput formula.
- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, [Chapter 6, §6.4.2, equation (6.1), p. 112](https://homes.cs.washington.edu/~lazowska/qsp/Images/Chap_06.pdf): Little's law applied to the queueing network as a whole.
