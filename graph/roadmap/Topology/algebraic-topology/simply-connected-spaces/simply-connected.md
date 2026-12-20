# Simply connected space

A topological space $X$ is *simply connected* if it is path-connected and, for every base point $x_0 \in X$, the fundamental group $\pi_1(X,x_0)$ is trivial: its only element is the class of the constant loop at $x_0$. Here path-connectedness requires $X$ to be nonempty.

## Depends on

- [Topological space](../../topological-spaces/topological-space.md)
- [Path-connected space](../../general-topology/connectedness/path-connected-space.md)
- [Fundamental group at a base point](../fundamental-group/fundamental-group.md)
- [Trivial group](../../../GroupTheory/group-basics/group-operations-and-identities/the-trivial-group/the-commutative-group-structure-on-the-one-point.md)

## Proof depends on

None.

## Sources

- The mathlib Community, *mathlib4*, [the based-loop criterion for simple connectivity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/SimplyConnected.lean#L109-L111). This uses homotopy to the constant loop, expressed here as [equality of path classes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Homotopy/Path.lean#L303-L319) with [the identity in the fundamental group](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean#L34-L45).
- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (not read; unverified).
