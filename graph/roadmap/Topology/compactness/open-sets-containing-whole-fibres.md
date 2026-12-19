# Closed maps and open sets containing whole fibres

Let $p:X\to Y$ be a map of topological spaces. It sends closed sets to closed sets if and only if for every open $W\subseteq X$ the following subset of $Y$ is open:

$$
\{b\in Y:p^{-1}(\{b\})\subseteq W\}.
$$

## Sources

- Mathlib, [`isClosedMap_iff_kernImage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Basic.lean#L582-L590) and [`Set.kernImage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L154).
