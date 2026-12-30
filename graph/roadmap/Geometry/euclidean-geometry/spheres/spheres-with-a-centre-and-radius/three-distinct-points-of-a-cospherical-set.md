# Three distinct points of a cospherical set are affinely independent

Let $P$ be a real affine space modeled on a real inner product space $V$, with distance $d(x,y)=\lVert x-y\rVert$. No finite-dimensionality assumption is needed. Let $S\subseteq P$ be cospherical: there are a centre $c\in P$ and a radius $r\in\mathbb R$ such that $d(x,c)=r$ for every $x\in S$ ([Centre and signed radius](centre-and-signed-radius.md)).

If $p_1,p_2,p_3\in S$ are pairwise distinct, the ordered triple $(p_1,p_2,p_3)$ is affinely independent over $\mathbb R$ ([Vanishing affine relations](../../../../LinearAlgebra/affine-spaces/affine-independence/vanishing-affine-relations.md)). In other words, the vectors $p_2-p_1$ and $p_3-p_1$ are linearly independent over $\mathbb R$.

## Sources

- Mathlib, [`EuclideanGeometry.Cospherical.affineIndependent_of_mem_of_ne`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Basic.lean#L424-L430 "EuclideanGeometry.Cospherical.affineIndependent_of_mem_of_ne"), with [cosphericity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Sphere/Basic.lean#L149-L150 "EuclideanGeometry.Cospherical") and [affine independence in terms of differences](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/Independent.lean#L133-L136 "affineIndependent_iff_linearIndependent_vsub").
