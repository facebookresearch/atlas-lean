# Subspace, quotient and dependent product topologies

Let $A$ be open in a topological space $X$ and give $A$ the subspace topology. If $U$ is open in $A$, then its image under the inclusion $A\hookrightarrow X$ is open in $X$.

## Idea

A relatively open set is cut out by an ambient open set. When the subspace itself is open, this cut is an intersection of two ambient opens; for a closed interval inside the real line the same conclusion need not hold.

## Statements

- [A set open in an open subspace is open in the whole space (`IsOpen.trans`)](open-in-open-subspace-open.md)
- [A map into a product space is continuous iff each coordinate function is continuous](continuous-into-product-iff-coordinates.md) — Gives the coordinate test for continuous maps into a product, another topology induced by maps.
- [Countability thresholds for products](countability-thresholds-for-products.md) — Shows how the finite-coordinate description of basic opens controls countability in products.
- [Product topology](product-topology.md) — Describes the topology induced by all coordinate projections, to compare with that induced by a single inclusion.

## In Mathlib

- [Continuity of coordinate restriction to a principal lower set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/PreorderRestrict.lean#L28 "Preorder.continuous_restrictLe")
