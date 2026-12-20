# Topology on the units of a monoid

For a monoid $M$ equipped with a topology, give its group of units the topology induced by the map $u\mapsto (u,\operatorname{op}(u^{-1}))$ into $M\times M^{\mathrm{op}}$. Here each coordinate uses the underlying element of $M$, and the opposite monoid has the topology transported from $M$. Multiplication on $M$ need not be continuous.

## Idea

To track a unit one watches two coordinates, its value and its inverse. The opposite multiplication makes the second coordinate respect products in the same order as the first.

## Statements

- [The topology induced by a unit and its inverse (`Units.instTopologicalSpaceUnits`)](the-topology-induced-by-a-unit-and-its-inverse.md)

## In Mathlib

- [Taking units commutes with products of monoids as a multiplicative homeomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Units.lean#L41 "ContinuousMulEquiv.piUnits")
