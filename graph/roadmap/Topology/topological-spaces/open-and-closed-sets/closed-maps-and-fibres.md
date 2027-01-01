# Closed maps and fibres contained in an open set

Let $X$ and $Y$ be topological spaces and $f \colon X \to Y$ a function. Then $f$ sends closed
sets to closed sets if and only if, for every open set $U \subseteq X$, the set
$\{y \in Y \mid f^{-1}(\{y\}) \subseteq U\}$ is open in $Y$. This set includes every point
with empty fibre.

Source: Mathlib, [`isClosedMap_iff_kernImage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Basic.lean#L587 "isClosedMap_iff_kernImage").
