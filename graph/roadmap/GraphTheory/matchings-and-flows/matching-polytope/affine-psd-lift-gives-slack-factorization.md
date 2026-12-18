# An affine PSD lift gives a slack PSD factorization

Let $n\ge4$ be even and let $r$ be a natural number. If the perfect-matching polytope of the complete graph $K_n$ has an affine PSD lift of order $r$, then its unshifted slack matrix has a real PSD factorization of order $r$. For an edge row $e$, its entry at a perfect matching $M$ is $1$ when $e\in M$ and $0$ otherwise. For an odd-cardinality set $U\subseteq\{0,\ldots,n-1\}$, including a singleton, its row entry is $\#(M\cap\delta(U))-1$, where $\delta(U)$ is the set of edges with exactly one endpoint in $U$. Explicitly, there are positive-semidefinite real $r\times r$ matrices $A_i$ for the edge and odd-cut rows and $B_M$ for the perfect matchings such that

$$
S_{iM}=\operatorname{tr}(A_i B_M)
$$

for every row $i$ and perfect matching $M$. No equivariance or rank-one condition is imposed on the factors.

## Depends on

- [Affine PSD lift of the perfect-matching polytope](affine-psd-lift-of-perfect-matching-polytope.md)
- [Has Factorization](has-factorization.md)
- [Slack](slack.md)

## Proof depends on

- [A tight perfect matching for every slack row](tight-perfect-matching-for-every-slack-row.md)
- [A PSD certificate for a nonnegative affine functional](psd-certificate-for-nonnegative-affine-functional.md)

## Proof outline

Choose in the lifted affine section one positive-semidefinite preimage $B_M$ of every perfect-matching incidence vector. Each slack row extends to an affine functional that is nonnegative on the entire lifted section and vanishes at a tight matching. Apply the PSD certificate row by row to obtain the factors $A_i$; evaluating at the chosen preimages gives the unshifted slack entries exactly.

## Sources

- OpenAI Math, commit [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6), [`OAI.PerfectMatchingPSD.affineLift_hasFactorization`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingPSD/AffineFactorization.lean#L13-L40), a theorem checked with `leanprover/lean4:v4.34.1` and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
