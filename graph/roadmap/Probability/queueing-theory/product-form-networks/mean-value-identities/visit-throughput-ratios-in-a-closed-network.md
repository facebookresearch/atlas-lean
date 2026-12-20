# Visit-throughput ratios in a closed queueing network

Consider a single-class closed network of $N\ge 1$ single-server first-come, first-served stations with independent exponential service times of rates $\mu_i>0$ and an irreducible routing matrix, as in the [Gordon–Newell product form](../stationary-product-form-for-a-closed-queueing-network.md). Fix a strictly positive solution $\lambda$ of the closed traffic equations and, at each population $K\ge1$, use the stationary product-form law with weights $\lambda_i/\mu_i$ from that same solution. A service completion ends one visit; a customer routed back to the same station starts a new visit there. Let $X_i(K)$ be the stationary visit throughput of station $i$, the rate of service completions at station $i$.

Then for every $K\ge 1$ and all stations $i$ and $j$,

$$
\frac{X_j(K)}{X_i(K)}=\frac{\lambda_j}{\lambda_i}:
$$

the visit throughputs at each population are proportional to the fixed traffic solution, and only their common scale depends on $K$.

## Depends on

- [Stationary product form for a closed queueing network](../stationary-product-form-for-a-closed-queueing-network.md): the network and the stationary law associated with the chosen traffic solution.
- [Closed traffic equations](../routing-balance-in-a-closed-queueing-network.md)
- [Irreducible stochastic routing matrix](../../../markov-chains/kolmogorov-s-criterion-for-reversibility/is-irreducible.md)
- [Exponential service-time law](../../../distributions/continuous/exponential-distribution/integral-exp-measure-eq-set-integral.md)
- [Independence of random variables](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Stationary product form for a closed queueing network](../stationary-product-form-for-a-closed-queueing-network.md): the stationary law whose weights give the completion rates.

## Expansion

State the stationary intensity of marked service completions at station $i$, including returns to $i$: $X_i(K)=\mu_i\pi_K\{n:n_i\ge1\}$, where $\pi_K$ is the product-form law at population $K$. Isolate the evaluation of that busy-state probability from the product-form law. The off-diagonal queue-length generator does not count marked completions that leave the queue lengths unchanged.

## Sources

- M. Reiser and S. S. Lavenberg, [*Mean-value analysis of closed multichain queuing networks*](https://doi.org/10.1145/322186.322195), *Journal of the ACM* 27(2) (1980), 313–322: §2, pp. 314–315, for first-come, first-served exponential service, irreducible routing, and the unique product-form stationary law; equation (2.3), p. 315, the visit ratio $\theta_{r,l}$ as the throughput of chain $r$ through center $l$ in units of its throughput at the marked center, and the throughput equation (2.12), p. 316, $\lambda_{r,l}(\mathbf K)=\theta_{r,l}\,g(\mathbf K-\mathbf e_r)/g(\mathbf K)$.
- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology, January 5, 2017, [§7.8, p. 63](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf): after equation (7.20), $\lambda_j/\lambda_i=\Lambda_j/\Lambda_i$ is the fixed ratio of the throughputs at the two stations, determined once and for all from the traffic equations (7.12), and the closing remark of §7.8 says that (7.12) gives only the throughputs' proportions. Remark 7.9, p. 59, notes that the solution of (7.12) is determined up to a multiplicative constant and that the actual throughput depends on $K$.
