# Traffic equations for an open Jackson network

For an open Jackson network with external arrival rates $\lambda$ and internal routing matrix $P$, the traffic equations for a real row vector $\Lambda$ of total arrival rates are

$$
\Lambda_i=\lambda_i+\sum_{j=1}^N \Lambda_j p_{ji}\qquad (1\le i\le N).
$$

The equations express the balance of traffic at each station in equilibrium: the left side is the total arrival rate, and the right side separates the rate from outside and the rates routed from stations of the network, including the same station after immediate feedback. In row-vector notation they are $\Lambda=\lambda+\Lambda P$.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)

## Sources

- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definition 2.5, p. 313, and Theorem 2.6, p. 314, equation (2): the traffic equations with the sum over all stations, including $j=i$.
- L. Breuer and D. Baum, [*An Introduction to Queueing Theory and Matrix-Analytic Methods*](https://doi.org/10.1007/1-4020-3631-0_5), Springer (2005), Chapter 5, §2, p. 81, equation (5.10) and the preceding paragraph: total mean arrival and departure rates agree in equilibrium, and the routing sum includes all stations.
- O. J. Boxma, [*Stochastic Performance Modelling*](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), Eindhoven University of Technology lecture notes (January 5, 2017), §7.5, p. 57, equation (7.10): the same row-vector notation and the split into external and internal arrivals.
