# Vector bundle with Cⁿ transition maps

Let $k$ be a nontrivially normed field, $F$ a normed $k$-space and $n\in\mathbb{N}\cup\{\infty,\omega\}$. Let $B$ be a topological space that is a charted space with a model with corners $I_B$ on a normed $k$-space $E_B$; $B$ is not assumed to be a manifold. Let $E\to B$ be a topological fibre bundle with model fibre $F$ that is a topological vector bundle over $k$, each fibre $E_b$ being a $k$-module.

The bundle is a $C^n$ vector bundle with respect to $I_B$ if the following holds for every pair of trivializations $e,e'$ in its trivialization atlas. The map $b\mapsto e'_b\circ e_b^{-1}$, whose values are continuous linear maps $F\to F$, is $C^n$ on $\mathrm{base}(e)\cap\mathrm{base}(e')$, as a map from $B$ (with model $I_B$) to the normed space of continuous linear maps $F\to F$. Here $e_b:E_b\to F$ is the restriction of $e$ to the fibre over $b$. This is a property of the bundle and carries no extra data.

## Sources

- Mathlib, [`ContMDiffVectorBundle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Manifold/VectorBundle/Basic.lean#L316 "ContMDiffVectorBundle").
