# Differentiability of a section in fibre coordinates

Let $B$ be a charted space with a model with corners on a normed space over a nontrivially normed field $k$. Let $E\to B$ be a topological fibre bundle with model fibre a normed $k$-space $F$. For a point $x\in B$, let $e_x$ be the bundle's chosen trivialization at $x$. For any assignment $s(b)\in E_b$, not assumed continuous, write $\widehat s(b)=(b,s(b))$ for its map into the total space.

Then $\widehat s$ is differentiable at $x$ if and only if $b\mapsto \operatorname{pr}_2(e_x(\widehat s(b)))$ is differentiable at $x$ as a map to $F$. On the left this means continuity at $x$ and differentiability of the coordinate expression within the source model's range. Use the preferred extended chart at $x$ and that at $\widehat s(x)$, obtained from $e_x$ and the base chart at $x$. The right-hand side uses the same source chart, the ordinary linear coordinates on $F$, and the same fixed $e_x$ throughout a neighbourhood of $x$.

Source: Mathlib, [`mdifferentiableAt_section`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/MDifferentiable.lean#L74 "mdifferentiableAt_section").
