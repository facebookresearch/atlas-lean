# Restriction of a continuous map to a subspace

Let $X$ and $Y$ be topological spaces, let $S\subseteq X$ have the
[subspace topology](../lattice-of-topologies-and-induced-topologies/subspace-topology.md), and let
$f:X\to Y$ be continuous. Then $f|_S:S\to Y$, given by $x\mapsto f(x)$, is continuous.
The subset $S$ may be empty.

## Sources

- The mathlib Community, *mathlib4*, [`Pi.continuous_domRestrict_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Constructions.lean#L904-L908).
