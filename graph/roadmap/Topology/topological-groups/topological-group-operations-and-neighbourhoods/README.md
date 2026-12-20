# Topological group operations and neighbourhoods

On a fixed group $G$, a group topology is a topology for which multiplication and inversion are continuous. In neighbourhood terms, for every neighbourhood $W$ of $xy$ there are neighbourhoods $U$ of $x$ and $V$ of $y$ with $UV\subseteq W$; for every neighbourhood $W$ of $x^{-1}$ there is a neighbourhood $U$ of $x$ with $U^{-1}\subseteq W$. No separation condition is imposed.

## Idea

The group law stays fixed while the topology varies. Both the discrete and the indiscrete topology meet the two requirements, although their neighbourhoods are very different.

## Statements

- [Group topologies on a fixed group (`GroupTopology`)](group-topologies-on-a-fixed-group.md)

## In Mathlib

- [When multiplication in a group is separately continuous, left translation is a homeomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Basic.lean#L54 "Homeomorph.mulLeft")
- [In a topological group, dividing a fixed numerator by the variable gives a homeomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/ContinuousDiv.lean#L76 "Homeomorph.divLeft")
- [Continuous involutive inversion is a homeomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/ContinuousInv.lean#L182 "Homeomorph.inv")
- [Joint continuity of division as a condition on a topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Defs.lean#L122 "ContinuousDiv")
- [In a topological group, raising to a fixed integer power is continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/ZPow.lean#L30 "continuous_zpow")
- [A criterion at the identity for multiplication and inversion to be continuous everywhere](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Neighborhood.lean#L242 "IsTopologicalGroup.of_nhds_one")
