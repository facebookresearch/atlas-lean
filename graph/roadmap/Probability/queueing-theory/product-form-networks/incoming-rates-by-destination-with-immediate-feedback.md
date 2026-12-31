# Incoming rates by destination with immediate feedback

Let $\pi$ be the product weights for an open Jackson network with a
traffic solution $0\le\Lambda_i<\mu_i$ at all stations, and let $q$ be
the off-diagonal rates of its queue-length chain. For $n\in\mathbb Z_{\ge0}^N$
and a station $i$ with $n_i>0$, put $u=n-e_i$. The weighted rate into $n$
from transitions that bring a customer to $i$ is

$$
\pi(u)q(u,n)+\sum_{j\ne i}\pi(u+e_j)q(u+e_j,n)
=\pi(n)\mu_i(1-p_{ii}).
$$

The sum runs over the other stations. If $n_i=0$, there is no incoming
transition of this kind.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)
- [Queue-length chain of an open Jackson network](open-jackson-queue-length-chain.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Product weights for an open Jackson network](open-jackson-product-weights.md)

## Proof depends on

- [One-customer shift of Jackson product weights](one-customer-shift-of-jackson-product-weights.md): apply the shift at $u$ for each sending station $j$, and then for $i$ itself.
- [Multiplying a finite sum by a constant](../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): factor $\pi(u)$ out of the incoming sum after shifting the weights.
- [Sum over a union of pairwise disjoint finite sets](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md): split the traffic sum at $i$ into the term $\Lambda_i p_{ii}$ and the remaining terms.
- [Reindexing a finite sum by a bijection](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-nbij.md): index the internal predecessors by their unique sending stations $j\ne i$.

## Expansion

Formalize the predecessor enumeration without treating $u+e_i=n$ as an off-diagonal predecessor.

## Sources

Derived from the queue-length rates, the one-customer shift and the traffic equation at the receiving station.
