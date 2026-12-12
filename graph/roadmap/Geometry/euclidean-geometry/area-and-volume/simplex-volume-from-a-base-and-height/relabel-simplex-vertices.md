# Relabelling the vertices preserves simplex volume

Let $S$ be a simplex on affinely independent vertices $p_0,\ldots,p_n$ in an affine space with the norm metric of a real inner product space. For nonnegative integers $n,m$ and any bijection $e:\{0,\ldots,n\}\to\{0,\ldots,m\}$, form the simplex whose vertex at $j$ is $p_{e^{-1}(j)}$. Its volume equals the volume of $S$. This includes a simplex with just one vertex.

Source: Mathlib, [Affine.Simplex.volume_reindex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Basic.lean#L48 "Affine.Simplex.volume_reindex").
