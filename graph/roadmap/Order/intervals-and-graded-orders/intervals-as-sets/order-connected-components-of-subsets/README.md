# Order-connected components of subsets

Let $S$ be a subset of a linear order $X$, and let $x\in X$. The order-connected component of $S$ at $x$ is the set of all $y\in X$ such that the closed interval from $\min(x,y)$ to $\max(x,y)$ is contained in $S$. If $x\notin S$, the component is empty because every such interval contains $x$. If $x\in S$, the component contains $x$.

## Idea

A missing point in the interval acts as a barrier even if both endpoints belong to the set.

## Statements

- [Order-connected components of subsets (`Set.ordConnectedComponent`)](order-connected-components-of-subsets.md).
