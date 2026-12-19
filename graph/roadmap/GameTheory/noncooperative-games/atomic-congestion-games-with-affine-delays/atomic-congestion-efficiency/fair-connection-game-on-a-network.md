# Fair connection game on a network

A *fair connection game* has sets of players, vertices and edge labels, not necessarily finite. Each label names an edge with a tail, a head and a nonnegative real cost $c_e$. The edge allows traversal from tail to head and, if it is bidirectional, in reverse at the same cost under the same label. Distinct labels may have the same endpoints. Each player $i$ has a source $s_i$ and a sink $t_i$.

A strategy for player $i$ is a finite walk from $s_i$ to $t_i$ in which all visited vertices, including the source, are distinct. The empty walk is allowed when $s_i=t_i$; a route need not exist for every pair. In the associated [fair cost-sharing game](../../potential-games/fair-cost-sharing.md), the resources used by a route are its distinct edge labels. Each used edge's cost is divided equally among the players using it.

## Related topics

- With finitely many players and edges, the [social cost of a profile](../network-cost-eq-subnetwork-cost.md) is the sum of the costs of the distinct edge labels in the union of the chosen routes.
- Under the same finiteness assumptions, a finite edge set is *feasible* if it contains a route for every player. For each real cost bound $c$, [a feasible edge set of cost at most $c$ exists exactly when a route profile of cost at most $c$ exists](../exists-feasible-cost-le-iff.md). The union of routes chosen inside a feasible edge set can cost less than the set, since extra edges may be unused. If any feasible set exists, the two minima agree. For an undirected network this is the minimum-cost Steiner forest problem for the terminal pairs.

## Sources

- Elliot Anshelevich et al., "The Price of Stability for Network Design with Fair Cost Allocation", SIAM Journal on Computing 38(4), 2008, pp. 1602–1623, §1 (pair-terminal model and network cost) and §2 (equal edge shares).
- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
