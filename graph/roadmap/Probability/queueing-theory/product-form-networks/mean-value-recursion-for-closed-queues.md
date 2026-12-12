# Mean-value recursion for closed queueing networks

Consider a single-class closed network of $N\ge 1$ single-server first-come, first-served stations with independent exponential service times of rates $\mu_i>0$ and an irreducible routing matrix, as in the [Gordon–Newell product form](stationary-product-form-for-a-closed-queueing-network.md). Fix a strictly positive solution $\lambda$ of the closed traffic equations and, at each positive integer population $K$, use the stationary product-form law with weights $\lambda_i/\mu_i$ from that same solution. The resulting ratios $\lambda_j/\lambda_i$ are visit-throughput ratios, not external arrival rates. A service completion ends one visit. A customer routed back to the same station joins the back of that queue for a new visit, which counts toward throughput even though the queue lengths do not change at that instant.

Let $L_i(K)$ be the stationary mean number of customers at station $i$, $X_i(K)$ its stationary visit throughput (the rate of service completions at station $i$), and $S_i(K)$ the stationary mean duration of a visit sampled at arrival epochs to that station, including service. Then $L_i(0)=0$, and for $K\ge 1$,

$$
S_i(K)=\frac{L_i(K-1)+1}{\mu_i},\qquad
X_i(K)=\frac{K}{\sum_{j=1}^N (\lambda_j/\lambda_i) S_j(K)},\qquad
L_i(K)=X_i(K)S_i(K).
$$

These relations give the exact stationary means in order of increasing population, starting with $S_i(1)=1/\mu_i$, without evaluating the product-form normalizing constant. Each population step uses $O(N)$ arithmetic operations.

## Depends on

- [Stationary product form for a closed queueing network](stationary-product-form-for-a-closed-queueing-network.md): the network and the stationary law associated with the chosen traffic solution.
- [Closed traffic equations](routing-balance-in-a-closed-queueing-network.md)
- [Irreducible stochastic routing matrix](../../markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Exponential service-time law](../../distributions/continuous/exponential-distribution/integral-exp-measure-eq-set-integral.md)
- [Independence of random variables](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Expected value](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Mean visit time at a single-server station of a closed queueing network](mean-value-identities/mean-visit-time-at-a-single-server-station.md): the first relation.
- [Population identity for a closed queueing network](mean-value-identities/population-identity-for-a-closed-network.md): the second relation.
- [Little's law at a station of a closed queueing network](mean-value-identities/station-littles-law-in-a-closed-network.md): the third relation.

## Sources

- M. Reiser and S. S. Lavenberg, [*Mean-value analysis of closed multichain queuing networks*](https://doi.org/10.1145/322186.322195), *Journal of the ACM* 27(2) (1980), 313–322: §2, pp. 314–315, for first-come, first-served exponential service, irreducible routing, and the unique product-form stationary law; §3, equations (3.1) and (3.3)–(3.5), p. 318, give the three relations for a single-server FCFS center in the chain notation of §2 and start the recursion from zero customers. Algorithm 1, pp. 318–319, is the recursion, and p. 319 bounds its cost by $4RL$ operations per recursive step for $R$ chains and $L$ centers. Equation (3.1) is Corollary 1, equation (2.17), p. 317.
- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology, January 5, 2017, [§7.6, equations (7.11)–(7.12), and §7.8, equations (7.18)–(7.21), pp. 61–63](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf): product form, traffic ratios, the stationary mean relations and the one-customer initialization. The network and traffic solution are paired explicitly here.
- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, [Chapter 6, §6.4.2, equations (6.1)–(6.3), p. 112, and §6.4.2.1, equation (6.4) and Algorithm 6.2, pp. 114–116](https://homes.cs.washington.edu/~lazowska/qsp/Images/Chap_06.pdf): the exact iteration from zero customers, with one common throughput denominator per population, and its operation count.
