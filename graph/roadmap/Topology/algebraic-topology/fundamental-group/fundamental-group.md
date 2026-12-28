# Fundamental group at a base point

Let $X$ be a topological space and let $x_0 \in X$. The *fundamental group* $\pi_1(X,x_0)$ is the group of arrows from $x_0$ to itself in the [fundamental groupoid](../homotopy-theory/fundamental-groupoid.md). An element $[\gamma]$ is the class of a loop $\gamma$ at $x_0$ under homotopies that keep both endpoints fixed at $x_0$.

For loops $\gamma$ and $\delta$ at $x_0$, the product $[\gamma][\delta]$ is represented by following $\delta$ first and then $\gamma$. The constant loop represents the identity, and reversing a loop represents the inverse of its class.

## Sources

- The mathlib Community, *mathlib4*, [arrows in the fundamental groupoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/Basic.lean#L285-L294) and [`FundamentalGroup` and its group operations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean#L34-L45).
