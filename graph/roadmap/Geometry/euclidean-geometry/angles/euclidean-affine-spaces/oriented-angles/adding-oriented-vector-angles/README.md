# Adding oriented vector angles

In an oriented two-dimensional real inner product space, take three nonzero vectors $u,v,w$. The [oriented angle](../oriented-angle-of-vectors.md) from $u$ to $w$ is the sum, modulo $2\pi$, of the turns from $u$ to $v$ and from $v$ to $w$.

## Idea

Think of $v$ as a waypoint for the turn: going from $u$ to $v$ and then from $v$ to $w$ records the same angle as turning directly from $u$ to $w$.

Source: Mathlib, [`Orientation.oangle_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Angle/Oriented/Basic.lean#L451 "Orientation.oangle_add").

## Statements

- [Angle addition through an intermediate vector](angle-addition.md)
- [Swapping the vectors negates the angle](swapping-vectors.md)
- [Changing the orientation negates the angle](opposite-orientation.md)
