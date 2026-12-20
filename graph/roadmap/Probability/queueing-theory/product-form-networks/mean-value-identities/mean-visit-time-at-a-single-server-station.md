# Mean visit time at a single-server station of a closed queueing network

Consider a single-class closed network of $N\ge 1$ single-server first-come, first-served stations with independent exponential service times of rates $\mu_i>0$ and an irreducible routing matrix, as in the [Gordon–Newell product form](../stationary-product-form-for-a-closed-queueing-network.md). Fix a strictly positive solution $\lambda$ of the closed traffic equations and, at each population $K\ge0$, use the stationary product-form law with weights $\lambda_i/\mu_i$ from that same solution; at $K=0$ the network is empty. A service completion ends one visit; a customer routed back to the same station joins the back of that queue for a new visit.

Let $L_i(K)$ be the stationary mean number of customers at station $i$, so that $L_i(0)=0$, and let $S_i(K)$ be the stationary mean duration of a visit sampled at arrival epochs to that station, including service. Then for every $K\ge 1$ and every station $i$,

$$
S_i(K)=\frac{L_i(K-1)+1}{\mu_i}.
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

- [The arrival theorem for closed product-form networks](../the-arrival-theorem-for-closed-product-form-networks.md): remove the arriving customer before counting the customers observed at its destination.
- [The memoryless property characterizes the exponential law](../../../distributions/continuous/exponential-distribution/memoryless-property-characterizes-the-exponential-law.md): the residual service of the customer in service at the arrival epoch.

## Expansion

- State the stationary arrival-epoch law at a specified destination for the marked completion-and-routing process. Include self-routes, excluding the completing customer before it rejoins the queue; the queue-length jump chain alone does not count those events.
- State and link the conditional mean time at a single-server FCFS exponential station of a customer that finds $m$ other customers there on arrival, $(m+1)/\mu_i$, whose proof uses the memoryless property for the residual service of the customer in service. Reiser and Lavenberg read their equation (2.17) this way, with the arrival theorem, on p. 317.

## Sources

- M. Reiser and S. S. Lavenberg, [*Mean-value analysis of closed multichain queuing networks*](https://doi.org/10.1145/322186.322195), *Journal of the ACM* 27(2) (1980), 313–322: §2, pp. 314–315, for first-come, first-served exponential service, irreducible routing, and the unique product-form stationary law; Corollary 1, equation (2.17), p. 317, $w_{r,l}(\mathbf K)=\tau_{r,l}[1+n_l(\mathbf K-\mathbf e_r)]$ for a single-server FCFS, PS or LCFSPR center, proved from Theorem 1, equation (2.14), pp. 316–317. On p. 317 they explain it by the arrival theorem: a chain-$r$ customer arriving at center $l$ in $Q(\mathbf K)$ sees $Q(\mathbf K-\mathbf e_r)$ in equilibrium, so its mean time at the center is its own mean service time plus the mean backlog upon arrival.
- K. C. Sevcik and I. Mitrani, [*The distribution of queuing network states at input and output instants*](https://doi.org/10.1145/322248.322257), *Journal of the ACM* 28(2) (1981), 358–371: §2, pp. 360–362, and equations (3)–(4), for the fixed closed-subchain population and the input/output epochs with the joining job excluded; Theorem 1, equation (14b), p. 364: in a closed subchain of a BCMP network, a job arriving at a node sees the equilibrium distribution of the network with one less job in that subchain.
- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology, January 5, 2017, [§7.8, equation (7.19), p. 62](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf): the arrival-theorem step of the mean-value algorithm.
- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, [Chapter 6, §6.4.2, equation (6.3), p. 112, and §6.4.2.1, equation (6.4), p. 114](https://homes.cs.washington.edu/~lazowska/qsp/Images/Chap_06.pdf): residence time at a queueing center from the queue length seen on arrival, which equals the mean queue length with one customer fewer.
