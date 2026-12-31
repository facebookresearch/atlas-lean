# One-customer shift of Jackson product weights

Let $\Lambda$ solve the traffic equations of an open Jackson network with
$0\le\Lambda_i<\mu_i$ at each station. Let $\pi$ be its product weights
and $e_i$ the $i$th coordinate vector. For every queue-length vector
$n\in\mathbb Z_{\ge0}^N$ and every station $i$,

$$
\mu_i\,\pi(n+e_i)=\Lambda_i\,\pi(n).
$$

This form does not require division by a traffic rate or a state weight.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Product weights for an open Jackson network](open-jackson-product-weights.md)
- [Queue-length chain of an open Jackson network](open-jackson-queue-length-chain.md): notation for $n$ and $e_i$.

## Proof depends on

- [Balance distribution of the M/M/1 queue](../markovian-queues/mm1-balance-distribution.md): take the birth rate $\Lambda_i$ and death rate $\mu_i$ in the balance relations, including $\Lambda_i=0$.
- [Product over a disjoint union of finite sets](../../../Chemistry/analytical-chemistry/mass-spectrometry-and-isotope-patterns/nominal-pattern-union.md): split the station set into $\{i\}$ and its complement.
- [Congruence of products over finite sets](../../../ComputerScience/heuristic-search-and-planning/markov-decision-processes/weight-eq-prod-of-step-weights.md): all factors outside $i$ agree before and after the shift.

## Expansion

Lift the one-station relation by multiplying both sides by the same product of the other factors, including the empty product for a single station.

## Sources

Derived from the adjacent-state balance of the geometric weights.
