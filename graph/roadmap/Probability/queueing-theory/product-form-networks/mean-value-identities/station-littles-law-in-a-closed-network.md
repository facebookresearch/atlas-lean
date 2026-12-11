# Little's law at a station of a closed queueing network

Consider a single-class closed network of $N\ge 1$ single-server first-come, first-served stations with independent exponential service times of rates $\mu_i>0$ and an irreducible routing matrix, as in the [Gordon–Newell product form](../stationary-product-form-for-a-closed-queueing-network.md). Fix a strictly positive solution $\lambda$ of the closed traffic equations and, at each population $K\ge1$, use the stationary product-form law with weights $\lambda_i/\mu_i$ from that same solution. A service completion ends one visit; a customer routed back to the same station joins the back of that queue for a new visit.

Let $L_i(K)$ be the stationary mean number of customers at station $i$, $X_i(K)$ its stationary visit throughput, the rate of service completions at station $i$, and $S_i(K)$ the stationary mean duration of a visit sampled at arrival epochs to that station, including service. Then for every $K\ge 1$ and every station $i$,

$$
L_i(K)=X_i(K)\,S_i(K).
$$

## Depends on

- [Stationary product form for a closed queueing network](../stationary-product-form-for-a-closed-queueing-network.md): the network and the stationary law associated with the chosen traffic solution.
- [Closed traffic equations](../routing-balance-in-a-closed-queueing-network.md)
- [Irreducible stochastic routing matrix](../../../markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Exponential service-time law](../../../distributions/continuous/exponential-distribution/integral-exp-measure-eq-set-integral.md)
- [Independence of random variables](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Expected value](../../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Little's law](../../littles-law/littles-law.md): the sample-path relation underlying the stationwise stationary identity.

## Expansion

- State the marked visit-arrival process, including self-routes, and its stationary arrival-epoch law, normalized by its positive intensity.
- Link a stationary marked-point occupation formula for a family of intervals with marks giving their lengths: the expected number of intervals covering a fixed time is the intensity times the mean length under the normalized mark law. Identify station occupancy with the number of visit intervals covering that time.

## Sources

- M. Reiser and S. S. Lavenberg, [*Mean-value analysis of closed multichain queuing networks*](https://doi.org/10.1145/322186.322195), *Journal of the ACM* 27(2) (1980), 313–322: §2, pp. 314–315, for first-come, first-served exponential service, irreducible routing, and the unique product-form stationary law; equation (3.4), p. 318, "Little's equation for each service center", $n_{r,l}=\lambda_{r,l}w_{r,l}$, with the throughput $\lambda_{r,l}$ of a chain through a center and the mean waiting time $w_{r,l}$ including service as defined in §2, pp. 314–315.
- K. C. Sevcik and I. Mitrani, [*The distribution of queuing network states at input and output instants*](https://doi.org/10.1145/322248.322257), *Journal of the ACM* 28(2) (1981), 358–371: §2, equations (3)–(4), pp. 361–362, define input and output epochs; §3, equation (8), p. 362, normalizes event counts by total input intensity.
- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology, January 5, 2017, [§7.8, equation (7.18), p. 62](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf): Little's formula for a station of the closed product-form network of §7.6.
- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, [Chapter 6, §6.4.2, equation (6.2), p. 112](https://homes.cs.washington.edu/~lazowska/qsp/Images/Chap_06.pdf): Little's law applied to the service centers individually, in terms of residence times per job.
