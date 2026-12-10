# Unique differentials on the image of a set

Let $M$ and $N$ be topological spaces with charts into topological spaces $H$ and $H'$, respectively. Fix models with corners $I:H\to E$ and $J:H'\to F$, where $E$ and $F$ are normed spaces over the same nontrivially normed field $K$. Let $S\subseteq M$ have the unique differential property at each of its points. Suppose $f:M\to N$ is differentiable within $S$ at every $x\in S$, and each derivative within $S$ has dense range in $T_{f(x)}N$. Then $f(S)$ has the unique differential property at every one of its points.

Here a set has the unique differential property at a point if, in the preferred extended chart there, the coordinate point lies in the closure of the coordinate set and the $K$-linear span of its tangent cone there is dense in the model normed space. The coordinate set consists of points in the range of the model with corners whose inverse chart values lie in the given set.

Source: Mathlib, [`UniqueMDiffOn.image_denseRange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/UniqueDifferential.lean#L67 "UniqueMDiffOn.image_denseRange").
