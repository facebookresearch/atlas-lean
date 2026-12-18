# Total latency of a capacity-constrained multicommodity routing

For a finite edge set and a finite path set with designated commodities, take real edge
capacities, a real demand for each commodity, and a real flow on each path. Negative path
flow or failure to meet any demand gives infinite cost. Otherwise each edge contributes its
load times its residual-capacity latency. With positive capacities a load at or above capacity
therefore gives infinite total cost.

## Sources

- Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.5, p. 166 (infinite latency at capacity). The path-flow formulation with a demand-admission penalty and its comparison theorem are developed and proved here.
