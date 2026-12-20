# Topological group operations and neighbourhoods

Let $G$ be a group with a topology. Suppose multiplication is continuous at $(1,1)$, inversion is continuous at $1$, and for every $g\in G$ the neighbourhoods of $g$ are precisely the left translates by $g$ of neighbourhoods of $1$. If each conjugation $x\mapsto gxg^{-1}$ is continuous at $1$, then multiplication and inversion are continuous everywhere.

## Idea

Left translation carries a test at the identity to a test at a chosen point. Conjugation is what lets the same test control translations on the right, even when multiplication does not commute.

## Statements

- [Testing group operations at the identity (`IsTopologicalGroup.of_nhds_one`)](testing-group-operations-at-the-identity.md)

## In Mathlib

- [Left translation by a group element is a homeomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Basic.lean#L54 "Homeomorph.mulLeft")
- [Dividing a fixed numerator by the variable gives a homeomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/ContinuousDiv.lean#L76 "Homeomorph.divLeft")
- [Continuous involutive inversion is a homeomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/ContinuousInv.lean#L182 "Homeomorph.inv")
- [Joint continuity of division as a condition on a topology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Defs.lean#L122 "ContinuousDiv")
- [Raising to a fixed integer power is continuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/ZPow.lean#L30 "continuous_zpow")
