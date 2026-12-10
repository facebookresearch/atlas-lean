# Rank-sized orthonormal row factorization

Every finite real matrix $A$ of rank $r$ can
be written $A = C H$ with $C$ having $r$ columns and $H$ having $r$ rows. The rows of $H$ have
unit norm and are pairwise orthogonal: $H H^{\mathsf T} = I_r$. The statement includes $r=0$,
when the product has an empty summation index. Pass `rfl` to use the rank of $A$ directly, or a
rank equality to index the factors by a known dimension.
