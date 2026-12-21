# Nonvanishing of a Vandermonde determinant over a domain

Let $R$ be a commutative integral domain, $n\ge 0$ and $v_0,\ldots,v_{n-1}\in R$. Write $V$ for the $n\times n$ matrix with $V_{ij}=v_i^j$ for $0\le i,j<n$, with zeroth powers equal to one. Then

$$
\det V\ne 0\quad\Longleftrightarrow\quad
v_i\ne v_j\ \text{whenever }0\le i<j<n.
$$

For $n=0$ the empty determinant is one and the distinctness condition is vacuous.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`Matrix.det_vandermonde_ne_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L234-L237), with the entry convention in [`Matrix.vandermonde_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Vandermonde.lean#L99).
