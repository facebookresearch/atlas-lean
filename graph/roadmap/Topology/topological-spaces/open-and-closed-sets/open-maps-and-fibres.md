# Open maps and fibres contained in a closed set

Let $X$ and $Y$ be topological spaces and $f \colon X \to Y$ a function. Then $f$ sends open
sets to open sets if and only if, for every closed set $C \subseteq X$, the set
$\{y \in Y \mid f^{-1}(\{y\}) \subseteq C\}$ is closed in $Y$. This set includes every point
with empty fibre.

Source: Mathlib, [`isOpenMap_iff_kernImage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Maps/Basic.lean#L497 "isOpenMap_iff_kernImage").
