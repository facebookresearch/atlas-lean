# Decomposition of the busy period into sub-busy periods

Consider a first-come, first-served M/G/1 queue with Poisson arrivals of rate $\lambda>0$ and one work-conserving server. The service times are independent and identically distributed, nonnegative and independent of the arrivals, with common mean $m>0$ and $\lambda m<1$. Let $P$ be the length of the busy period started by an arrival to an empty queue. Let $B$ be the first customer's service time, and $N(B)$ the number of further arrivals during this service. Conditional on $B=t$, this count has the Poisson law with mean $\lambda t$.

Take independent copies $P_1,P_2,\ldots$ of $P$, independent of the pair $(B,N(B))$. Then

$$
P \stackrel{d}{=} B+\sum_{k=1}^{N(B)}P_k,
$$

where the sum is zero if nobody arrives during the first service. The count need not be independent of $B$.

## Depends on

- [Poisson process](../../../point-processes/poisson-processes/is-poisson-process.md)
- [Poisson arrivals during an independent service time](../poisson-arrivals-during-an-independent-service-time.md)

## Proof depends on

- [Restart of a Poisson process at a stopping time](../../../point-processes/poisson-processes/restart-at-a-stopping-time.md)
- [The workload does not depend on the service order](../the-workload-does-not-depend-on-the-service-order.md)

## Proof idea

Following Adan and Resing (§7.9, the argument for relation (7.19)): label the arrivals during the first service in order. After the first customer leaves, serve the first labeled customer and all arrivals generated during that family's services before turning to the next label. This work-conserving order leaves the end of the original busy period unchanged, so each label contributes a sub-busy period. Reveal each service requirement only when service begins. At the first departure and at each family completion, restart future arrivals and use the independent, as yet unrevealed service requirements of the waiting labels. The resulting sub-busy periods are independent copies of $P$.

## Expansion

The strong Markov property for the marked arrival process restarts future arrivals at each almost surely finite completion time. It does not give a fresh service requirement for a customer who has already arrived. For that step, use the history that reveals the independent, identically distributed service marks only at service starts. The proof must separately show that the queued labels’ unrevealed marks retain their joint product law independently of that history.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), March 26, 2015, §7.9, p. 73, relation (7.19) and the conditioning argument below it.
- J. Abate and W. Whitt, [“Solving probability transform functional equations for numerical inversion”](https://www.columbia.edu/~ww2040/solve.pdf), *Operations Research Letters* (1992), §2, equations (2.2)–(2.3), for the independent-copy formulation.
