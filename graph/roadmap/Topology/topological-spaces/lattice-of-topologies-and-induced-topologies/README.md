# Lattice of topologies and induced topologies

Given a topological space $X$, a set $Y$ and any function $f:X\to Y$, the coinduced topology on $Y$ declares $U\subseteq Y$ open exactly when $f^{-1}(U)$ is open in $X$. When $f$ is onto, this is the quotient topology; the construction itself needs no surjectivity.

## Idea

Think of choosing as many open sets downstairs as continuity will allow. A point outside the image imposes no restriction at all: for instance its singleton has empty preimage.

## Statements

- [Coinduced topology and the quotient topology (`TopologicalSpace.coinduced`)](quotient-topology.md)
- [Quotient map](quotient-map-topological.md) — Names the surjections whose given target topology coincides with this coinduced topology.
- [Subspace topology](subspace-topology.md) — Gives the complementary construction, transporting a topology back along an inclusion.

## In Mathlib

- [The order correspondence between generating families and topologies](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order.lean#L182 "TopologicalSpace.gciGenerateFrom")
