# Simple connectivity is invariant under homotopy equivalence

Let $X$ and $Y$ be topological spaces. Suppose there are continuous maps $f:X\to Y$ and $g:Y\to X$ such that $g\circ f$ is homotopic to the identity on $X$ and $f\circ g$ is homotopic to the identity on $Y$. Then $X$ is simply connected if and only if $Y$ is simply connected.

Here a simply connected space is nonempty and path connected, and every loop is homotopic to the constant loop at its base point through loops based there.

## Sources

- [Mathlib, `ContinuousMap.HomotopyEquiv.simplyConnectedSpace_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnected.lean#L56-L58).
