# Natural-number dimension of the dual space

Let $K$ be a field and $V$ a vector space over $K$. Its algebraic dual
$V^*=\operatorname{Hom}_K(V,K)$ is the space of all $K$-linear maps from
$V$ to $K$. Write $d_K(W)$ for the dimension of a $K$-vector space $W$
when it is finite-dimensional, and set $d_K(W)=0$ when it is infinite-dimensional.

Then

$$
d_K(V^*)=d_K(V).
$$

For infinite-dimensional $V$ both sides are zero by this convention.
The equality concerns natural numbers, not infinite cardinal dimensions.

## Sources

- Mathlib, [`Subspace.dual_finrank_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L542-L547), with the [field and vector space assumptions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dual/Lemmas.lean#L424-L429) and the [natural-number dimension convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Dimension/Finrank.lean#L53-L62).
