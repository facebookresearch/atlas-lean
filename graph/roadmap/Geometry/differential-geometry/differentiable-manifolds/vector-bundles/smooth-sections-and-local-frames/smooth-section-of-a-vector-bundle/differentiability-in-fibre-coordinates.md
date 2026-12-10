# Differentiability of a section in fibre coordinates

Let $B$ be a charted space with a model with corners on a normed space over a nontrivially normed field $k$. Let $E\to B$ be a topological fibre bundle with model fibre a normed $k$-space $F$. For a point $x\in B$, let $e_x$ be the bundle's chosen trivialization at $x$. For any section $s$, write $\widehat s(b)=(b,s(b))$ for its map into the total space.

Then $\widehat s$ is differentiable at $x$ if and only if $b\mapsto \operatorname{pr}_2(e_x(\widehat s(b)))$ is differentiable at $x$ as a map to $F$. The latter expression uses one fixed trivialization near $x$, not a new one at each $b$.

Source: Mathlib, [`mdifferentiableAt_section`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean#L74 "mdifferentiableAt_section").
