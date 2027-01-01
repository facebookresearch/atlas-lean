# Global balance of the Jackson product weights with immediate feedback

Consider an open Jackson network with single servers, in which immediate feedback is allowed: $p_{ii}$ may be positive. Let $\Lambda$ be a traffic solution with $0\le\Lambda_i<\mu_i$ for every station $i$, let $\pi$ be the Jackson product weights on $S=\mathbb Z_{\ge0}^N$, and let $q(n,m)$, for $n\ne m$, be the off-diagonal transition rates of the queue-length chain. Then for every $n\in S$ the total rate out of $n$ balances the total rate into $n$:

$$
\pi(n)\sum_{m\in S,\ m\ne n}q(n,m)=\sum_{m\in S,\ m\ne n}\pi(m)\,q(m,n).
$$

Each side has only finitely many nonzero terms. A service completion at station $i$ that sends the customer back to station $i$ leaves the state unchanged, so its rate $\mu_ip_{ii}$ enters neither side.

## Expansion

Formalize the partition of the incoming transitions into exits from
$n+e_i$ and arrivals at occupied stations. Compare their total with the
outgoing rate, omitting feedback on both sides.

## Depends on

- [Queue-length chain of an open Jackson network](open-jackson-queue-length-chain.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Product weights for an open Jackson network](open-jackson-product-weights.md)
- [Open Jackson network with single servers](open-jackson-network.md): the routing probabilities include a possible return to the same station.

## Proof depends on

- [Balance distribution of the M/M/1 queue](../markovian-queues/mm1-balance-distribution.md): for the identity $\mu_i\,\pi(n+e_i)=\Lambda_i\,\pi(n)$ of each geometric factor, which involves no division by $\Lambda_i$.
- [Traffic across a set of Jackson stations](traffic-across-a-set-of-jackson-stations.md): take all stations to match exits with the total external input.
- [One-customer shift of Jackson product weights](one-customer-shift-of-jackson-product-weights.md): the exit from $n+e_i$ contributes $\pi(n)\Lambda_i p_{i0}$.
- [Incoming rates by destination with immediate feedback](incoming-rates-by-destination-with-immediate-feedback.md): for each occupied station $i$, the arrival group contributes $\pi(n)\mu_i(1-p_{ii})$.
- [Sum over a union of pairwise disjoint finite sets](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md): group the finitely many predecessors and successors by their distinct changes in queue lengths.
- [Reindexing a finite sum by a bijection](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md): index exits by their station and internal transfers by the ordered pair of distinct stations.
- [Multiplying a finite sum by a constant](../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): factor out $\pi(n)$ and use $p_{i0}+\sum_{j\ne i}p_{ij}=1-p_{ii}$.

## Related results

- [Partial balance of Jackson product weights without immediate feedback](open-jackson-partial-balance.md): finer balance relations, for networks with $p_{ii}=0$ at every station.

## Sources

The balance equations are derived here. The proof is in the commit message. The following references are for the queue-length chain, the product weights and comparison only.

- L. Breuer and D. Baum, [*An Introduction to Queueing Theory and Matrix-Analytic Methods*](https://doi.org/10.1007/1-4020-3631-0_5), Springer (2005), Chapter 5, §2, pp. 82–84, Theorem 5.12 and equation (5.13): the direct global-balance proof in their Jackson-network model (not read; unverified).
- H. Daduna, [*Stochastic Networks with Product Form Equilibrium*](https://doi.org/10.1016/S0169-7161(01)19013-9), *Handbook of Statistics* 19 (2001), Definition 2.5 and Theorem 2.6, pp. 313–314: the product law as the stationary law of the queue-length chain, with routing back to the same station allowed (not read; unverified).
