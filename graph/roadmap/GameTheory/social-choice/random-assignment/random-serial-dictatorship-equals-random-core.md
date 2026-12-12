# Abdulkadiroğlu–Sönmez: random serial dictatorship equals the core from random endowments

In house allocation without ownership, random serial dictatorship with a uniformly random order induces exactly the same probability distribution over assignments as giving agents a uniformly random endowment and taking the core allocation of the resulting housing market.

**Theorem (Abdulkadiroğlu and Sönmez, 1998).** Let $n \ge 1$ agents with strict preferences over $n$ houses be assigned one house each. Random serial dictatorship draws a uniformly random ordering of the agents and lets agents choose their favourite remaining house in that order. The core from random endowments draws a uniformly random bijection $\omega$ from agents to houses, viewed as an initial endowment, and assigns the unique strict-core allocation of the housing market $(\omega, \succ)$, computed by top trading cycles. For every preference profile, the two procedures induce the same probability distribution over assignments.

## Expansion

Since both procedures draw uniformly from sets of size $n!$ (orderings of agents, respectively bijections from agents to houses), the theorem is equivalent to the counting statement that, for every assignment $\mu$, the number of orderings under which serial dictatorship yields $\mu$ equals the number of endowments under which top trading cycles yields $\mu$. The source proves this with an explicit bijection between these two sets for each $\mu$. Because several cycles may be exposed in the same round of top trading cycles, such a bijection must fix how the agents of simultaneously formed cycles are ordered and how an ordering is mapped back to a unique endowment.

Key unstated prerequisites needed before this node is ready for formalization:

- Top trading cycles and the unique strict core of a housing market
- Serial dictatorship outcomes as functions of the ordering of agents
- The source's bijection between orderings and endowments producing the same assignment, including its treatment of cycles formed in the same round

## Depends on

- [Random serial dictatorship: incentives and inefficiency](random-serial-dictatorship-incentives-and-inefficiency.md)
- [Top trading cycles for housing markets](../../matching-markets/housing-markets/top-trading-cycles-for-housing-markets.md)

## Proof depends on

- [Random serial dictatorship: incentives and inefficiency](random-serial-dictatorship-incentives-and-inefficiency.md)
- [Top trading cycles for housing markets](../../matching-markets/housing-markets/top-trading-cycles-for-housing-markets.md)

## Sources

- Atila Abdulkadiroğlu and Tayfun Sönmez, "Random serial dictatorship and the core from random endowments in house allocation problems", Econometrica 66(3) (1998), 689–701, [https://doi.org/10.2307/2998580](https://doi.org/10.2307/2998580) (main theorem).
