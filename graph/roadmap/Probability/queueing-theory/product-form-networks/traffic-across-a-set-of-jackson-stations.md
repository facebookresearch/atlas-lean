# Traffic across a set of Jackson stations

Let $I=\{1,\ldots,N\}$ be the stations of an open Jackson network with
external rates $\lambda_i$, routing probabilities $p_{ij}$ and exit
probabilities $p_{i0}=1-\sum_{j\in I}p_{ij}$. Let $\Lambda$ solve the
traffic equations. For any $A\subseteq I$, writing $A^c=I\setminus A$,

$$
\sum_{i\in A}\lambda_i+
\sum_{i\in A}\sum_{j\in A^c}\Lambda_j p_{ji}
=
\sum_{i\in A}\Lambda_i p_{i0}+
\sum_{i\in A}\sum_{j\in A^c}\Lambda_i p_{ij}.
$$

In particular $A=I$ gives $\sum_i\lambda_i=\sum_i\Lambda_i p_{i0}$.
Immediate feedback is allowed and no service-rate bound is required.

## Depends on

- [Open Jackson network with single servers](open-jackson-network.md)
- [Traffic equations for an open Jackson network](open-jackson-traffic-equations.md)
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Multiplying a finite sum by a constant](../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md): the sum of all flows out of a station includes the exit flow and the feedback flow.
- [Flow value](../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/flow-value.md): use a separate source for the external arrivals.
- [Source–sink cut](../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/is-stcut.md): put the source and precisely the stations in $A$ on one side, and the exit sink on the other.
- [Flow across a cut](../../../GraphTheory/matchings-and-flows/network-flows/max-flow-min-cut-theorem/cut-flow-eq.md): station conservation is the traffic equation together with the routing row sum.
- [Sum over a union of pairwise disjoint finite sets](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-bi-union.md): separate external arrivals into $A$ from those into $A^c$.

## Expansion

Formalize the finite flow with distinct source and sink, keeping the diagonal routing entries in the station equations.

## Sources

Derived from the traffic equations and the flow identity for a cut.
