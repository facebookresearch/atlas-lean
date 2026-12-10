# Unique differentials at a single image point

Let $M$ and $N$ be topological spaces with charts into topological spaces $H$ and $H'$, respectively. Fix models with corners $I:H\to E$ and $J:H'\to F$, where $E$ and $F$ are normed spaces over the same nontrivially normed field $K$. Let $S\subseteq M$, let $x\in M$, and suppose $S$ has the unique differential property at $x$. Suppose $f:M\to N$ has derivative $L$ at $x$ within $S$, where $L:E\to F$ is continuous and $K$-linear in the tangent space identifications. If the range of $L$ is dense in $F$, then $f(S)$ has the unique differential property at $f(x)$. There is no requirement that $x\in S$.

Here a set has the unique differential property at a point if, in the preferred extended chart there, the coordinate point lies in the closure of the coordinate set and the $K$-linear span of its tangent cone there is dense in the model normed space. The coordinate set consists of points in the range of the model with corners whose inverse chart values lie in the given set.

Source: Mathlib, [`UniqueMDiffWithinAt.image_denseRange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/UniqueDifferential.lean#L44 "UniqueMDiffWithinAt.image_denseRange").
