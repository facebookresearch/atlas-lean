# Testing group operations at the identity

Let $G$ be a group with a topology. Suppose multiplication is continuous at $(1,1)$, inversion is continuous at $1$, and for every $g\in G$ the neighbourhoods of $g$ are precisely the left translates by $g$ of neighbourhoods of $1$. If each conjugation $x\mapsto gxg^{-1}$ is continuous at $1$, then multiplication and inversion are continuous everywhere.

## Sources

Source: Mathlib, [`IsTopologicalGroup.of_nhds_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Neighborhood.lean#L242 "IsTopologicalGroup.of_nhds_one").
