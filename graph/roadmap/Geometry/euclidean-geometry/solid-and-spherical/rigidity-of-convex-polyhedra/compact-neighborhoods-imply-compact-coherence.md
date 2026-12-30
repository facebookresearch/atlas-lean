# Compact neighborhoods imply compact coherence

Let $Y$ be a topological space in which each point has a compact neighborhood. The neighborhood need not be open, and no separation axiom is assumed.

Then $Y$ is [compactly coherent](../../../../Topology/compactness/compactly-coherent-spaces/testing-openness-on-compact-subspaces.md): a subset $U\subseteq Y$ is open if $U\cap K$ is open in the subspace $K$ for every compact subset $K\subseteq Y$.

## Sources

- Mathlib, [`CompactlyCoherentSpace.of_weaklyLocallyCompactSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/CompactlyCoherentSpace.lean#L89 "CompactlyCoherentSpace.of_weaklyLocallyCompactSpace").
