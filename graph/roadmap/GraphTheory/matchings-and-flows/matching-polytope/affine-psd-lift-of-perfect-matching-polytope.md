# Affine PSD lift of the perfect-matching polytope

For natural numbers $n$ and $r$, let $E_n=\{(i,j):0\le i<j<n\}$ and let $P_n\subseteq\mathbb R^{E_n}$ be the convex hull of the incidence vectors of the perfect matchings of the complete graph $K_n$. An *affine PSD lift of order $r$* of $P_n$ is an affine subspace $L$ (which may be empty) of the real $r\times r$ matrices and an affine map $T:\mathbb R^{r\times r}\to\mathbb R^{E_n}$ such that

$$
T\bigl(L\cap\mathbb S^r_+\bigr)=P_n,
$$

where $\mathbb S^r_+$ is the cone of symmetric positive-semidefinite matrices. No parity restriction is imposed on $n$, and the order $r=0$ is allowed.

## Depends on

- [Perfect-matching polytope](perfect-matching-polytope.md)
- Affine subspaces and affine maps of finite-dimensional real matrix spaces, and positive-semidefinite matrices.

## Sources

- OpenAI Math, commit [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6), [`OAI.PerfectMatchingPSD.HasAffineLift`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingPSD/AffineModel.lean#L15-L18), a definition checked with `leanprover/lean4:v4.34.1` and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
