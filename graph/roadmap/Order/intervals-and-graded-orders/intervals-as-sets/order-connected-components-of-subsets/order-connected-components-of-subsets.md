# Order-connected components of subsets

Let $S$ be a subset of a linear order $X$, and let $x\in X$. The order-connected component of $S$ at $x$ is the set of all $y\in X$ such that the closed interval from $\min(x,y)$ to $\max(x,y)$ is contained in $S$. If $x\notin S$, the component is empty because every such interval contains $x$. If $x\in S$, the component contains $x$.

## Sources

- Mathlib, [`Set.ordConnectedComponent`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/OrdConnectedComponent.lean#L35 "Set.ordConnectedComponent").
