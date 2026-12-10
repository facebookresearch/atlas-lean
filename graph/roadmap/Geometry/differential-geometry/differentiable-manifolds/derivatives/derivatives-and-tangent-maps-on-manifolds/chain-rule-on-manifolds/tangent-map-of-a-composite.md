# The tangent map of a composite

Let $M$, $N$ and $P$ be charted topological spaces, each with a model with corners from its chart space into a normed space over the same nontrivially normed field $K$.

Suppose $f:M\to N$ and $g:N\to P$ are each differentiable at every point of their domain. For a map $h$, write $Th$ for its tangent map, which sends a vector $v$ at $x$ to the derivative of $h$ at $x$ applied to $v$, based at $h(x)$. As maps from $TM$ to $TP$,

$$
T(g\circ f)=Tg\circ Tf.
$$

Source: Mathlib, [`tangentMap_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/MFDeriv/Basic.lean#L1285 "tangentMap_comp").
