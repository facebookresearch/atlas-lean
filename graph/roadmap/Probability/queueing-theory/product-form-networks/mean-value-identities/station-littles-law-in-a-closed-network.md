# Little's law at a station of a closed queueing network

Consider a single-class closed network of $N\ge 1$ single-server FCFS stations with independent exponential service times of rates $\mu_i>0$, as in the [Gordon–Newell product form](../stationary-product-form-for-a-closed-queueing-network.md). Fix a strictly positive solution $\lambda$ of the closed traffic equations and, at each population $K\ge1$, use the stationary product-form law with weights $\lambda_i/\mu_i$ from that same solution. A service completion ends one visit; a customer routed back to the same station joins the back of that queue for a new visit.

Let $L_i(K)$ be the stationary mean number of customers at station $i$, $X_i(K)$ its stationary visit throughput, the rate of service completions at station $i$, and $S_i(K)$ the mean time in the station for a visit sampled at its arrival epochs, including service. Then for every $K\ge 1$ and every station $i$,

$$
L_i(K)=X_i(K)\,S_i(K).
$$

## Depends on

- [Stationary product form for a closed queueing network](../stationary-product-form-for-a-closed-queueing-network.md): the network and the stationary law associated with the chosen traffic solution.

## Proof depends on

- [Little's law](../../littles-law/littles-law.md): the sample-path relation underlying the stationwise stationary identity.

## Expansion

- State and link the stationary visit form of Little's law for a single station of this closed network, using stationary visit intensity and the mean duration at a visit arrival, including self-routed visits. Relate it to the sample-path identity without assuming a single long-run average represents the chosen stationary law when routing is reducible.

## Sources

- M. Reiser and S. S. Lavenberg, [*Mean-value analysis of closed multichain queuing networks*](https://doi.org/10.1145/322186.322195), *Journal of the ACM* 27(2) (1980), 313–322: equation (3.4), p. 318, "Little's equation for each service center", $n_{r,l}=\lambda_{r,l}w_{r,l}$, with the throughput $\lambda_{r,l}$ of a chain through a center and the mean waiting time $w_{r,l}$ including service as defined in §2, pp. 314–315.
- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology, January 5, 2017, [§7.8, equation (7.18), p. 62](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf): Little's formula for a station of the closed product-form network of §7.6.
- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, [Chapter 6, §6.4.2, equation (6.2), p. 112](https://homes.cs.washington.edu/~lazowska/qsp/Images/Chap_06.pdf): Little's law applied to the service centers individually, in terms of residence times per job.
