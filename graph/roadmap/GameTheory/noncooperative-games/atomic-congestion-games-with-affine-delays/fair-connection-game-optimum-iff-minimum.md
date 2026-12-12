# The social optimum of a fair connection game

On a finite network with nonnegative
edge costs, each player chooses a simple source-to-sink route. Edge labels preserve parallel
edges, and a bidirectional edge is one resource for both traversal directions.
`G.toFairCostSharing` splits each used edge's cost equally among its users, and its
`networkCost` is the construction cost of the union of the chosen routes.

Assuming every terminal pair admits a route, a social optimum is attained. A profile is
socially optimal exactly when its used-edge union is a minimum-cost feasible subnetwork
connecting all terminal pairs. In an undirected network this is the Steiner-forest
optimization problem; in a directed network feasibility respects source-to-sink direction.

## Sources

- E. Anshelevich et al., "The Price of Stability for Network Design with Fair Cost Allocation", SIAM J. Comput. 38(4) (2008), 1602–1623, §§1–2; É. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method", in *Algorithmic Game Theory*, Cambridge University Press (2007). Finiteness and terminal connectivity ensure attainment.
