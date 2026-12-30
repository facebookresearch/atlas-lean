# Stabilizer under restriction to a subgroup

Let $G$ be a group acting on a set $X$ on the left. Let $H$ be a subgroup of $G$ and $x\in X$. Write $G_x$ for the [stabilizer of $x$](../../stabilizer-group-action.md) in $G$ and $H_x$ for its stabilizer when the action is restricted to $H$. Then, as subgroups of $H$,

$$
\iota^{-1}(G_x)=H_x,
$$

where $\iota:H\hookrightarrow G$ is the inclusion. In other words, $H_x$ is the intersection $H\cap G_x$ viewed inside $H$. No normality or finiteness assumption is needed.

## Sources

- Mathlib, [`MulAction.stabilizer_subgroupOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Basic.lean#L360 "MulAction.stabilizer_subgroupOf").
