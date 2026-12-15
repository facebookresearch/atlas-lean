# The recursive definition of simplex volume

Let $S$ have ordered, affinely independent vertices $p_0,\ldots,p_n$ in an affine space whose distances are the norms of displacements in its real inner product space. Its real volume is defined recursively. A single vertex ($n=0$) has volume $1$. For $n\ge 1$, let $F_0$ be the simplex on the remaining vertices, in their given order, and $h_0$ the perpendicular distance from $p_0$ to their affine span. Then the defining rule is

$$
\operatorname{vol}(S)=\frac{h_0}{n}\operatorname{vol}(F_0).
$$

Source: Mathlib, [Affine.Simplex.volume](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Def.lean#L31 "Affine.Simplex.volume").
