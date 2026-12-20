# Open Jackson network with single servers

The network has $N\ge 1$ stations, indexed by $1,\ldots,N$. Each has one server, an unlimited waiting room and first-come, first-served discipline. External arrivals at station $i$ form a Poisson process of rate $\lambda_i\ge 0$, with the processes independent across stations and total rate $\lambda_+=\sum_{i=1}^N\lambda_i>0$. A service at station $i$ has the exponential law of rate $\mu_i>0$. Service times, including different visits by one customer, are mutually independent and independent of the external arrival processes.

After service at $i$, a customer immediately joins station $j$ with probability $p_{ij}\ge 0$, or exits with probability $p_{i0}=1-\sum_{j=1}^N p_{ij}\ge 0$. The choice is independent of the network's history given $i$. The destination $j$ may equal $i$: requiring $p_{ii}=0$ at all stations would restrict the network to one without immediate feedback.

Write $P=(p_{ij})_{1\le i,j\le N}$ for the internal routing matrix and $\lambda=(\lambda_1,\ldots,\lambda_N)$ for the row vector of external rates. Assume the extended routing matrix on $\{0,1,\ldots,N\}$, with $0$ denoting the exterior, is irreducible. Its station rows are $(p_{i0},p_{i1},\ldots,p_{iN})$, and its exterior row has entry $0$ at $0$ and entries $\lambda_j/\lambda_+$ at $1\le j\le N$. Thus the routing condition requires a positive-probability path from outside to every station and from every station to exit.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Irreducible stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definitions 2.4–2.5, pp. 312–313: service and arrival assumptions, the FCFS stations (here with one server each), and irreducible extended routing, allowing immediate feedback.
