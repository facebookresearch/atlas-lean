# Extending continuously from an open interval to its endpoints

Let $X$ be a densely ordered linear order with its order topology and $Y$ a regular topological space. Suppose $f:X\to Y$ is continuous on $(a,b)$, has a limit as $x$ approaches $a$ strictly from the right and has a limit as $x$ approaches $b$ strictly from the left. Define $g(x)$ by choosing a limit of $f$ along the neighbourhoods of $x$ restricted to $(a,b)$ whenever such a limit exists, and using an arbitrary value otherwise. Then $g$ is continuous on $[a,b]$. The regular target need not be Hausdorff, so limits need not be unique. No ordering of $a,b$ is required; when $a>b$ the conclusion concerns the empty set.

## Sources

Source: Mathlib, [`continuousOn_Icc_extendFrom_Ioo`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/ExtendFrom.lean#L31 "continuousOn_Icc_extendFrom_Ioo").
