# Constant-factor approximation of Nash social welfare for submodular valuations

Let each agent have a monotone submodular valuation $v_i : 2^M \to \mathbb{R}_{\ge 0}$ with $v_i(\emptyset) = 0$, accessible by value queries. There is a polynomial-time algorithm using polynomially many value queries that is an $O(1)$-approximation (with constant $380$) for maximum Nash social welfare; furthermore a deterministic $(4 + \varepsilon)$-approximation is achievable in polynomial time for every fixed $\varepsilon > 0$ by combining a matching of one good per agent with local search.

## Proof sketch

Keep only agent–good pairs of positive singleton value. If no matching covers all agents, return any allocation: the optimum is zero, since submodularity and $v_i(\emptyset)=0$ imply that a bundle of positive value contains a good of positive singleton value. Otherwise, among matchings assigning one distinct good to every agent, maximize the sum of the logarithms of the singleton values. Then improve the allocation of the remaining goods by local search, and finally recompute the matching of the matched goods given the local-search bundles; submodularity guarantees that a local optimum loses only a constant factor against any fixed allocation, and the matching step ensures the comparison allocation can be charged agent by agent.

## Depends on

- [Approximation ratio for the Nash social welfare objective](nash-social-welfare-approximation-ratio.md)
- [Submodular set function](../../../../ComputerScience/approximation-algorithms/maximum-n-times-coverage/is-submodular.md)

## Proof depends on

- [The Hungarian method for maximum-weight bipartite matching](../../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/weighted-bipartite-matching-and-assignment/hungarian-method-for-maximum-weight-bipartite-matching.md): its item 2 (every $M_k$ is extreme), on the bipartite graph of agents and goods keeping only the edges of positive singleton value, weighted by the logarithms of those values. When some matching covers every agent, the iterate $M_{|A|}$, for the set $A$ of agents, is a heaviest such matching; when none does, the method stops before $M_{|A|}$ (item 3), and that case is treated separately.

## Sources

- W. Li, J. Vondrák, "A constant-factor approximation algorithm for Nash social welfare with submodular valuations", FOCS 2021.
- J. Garg, E. Husić, W. Li, L. A. Végh, J. Vondrák, "Approximating Nash Social Welfare by Matching and Local Search", STOC 2023, arXiv:2211.03883.
