# A PSD certificate for a nonnegative affine functional

Let $I$ and $R$ be finite sets, let $L$ be an affine subspace of the real $R\times R$ matrices, and let $B_i\in L\cap\mathbb S^R_+$ for every $i\in I$, where $\mathbb S^R_+$ is the cone of symmetric positive-semidefinite matrices. Let $f$ be a real-valued affine functional on the matrix space that is nonnegative on $L\cap\mathbb S^R_+$. If there is an $i_0\in I$ with $f(B_{i_0})=0$, then there is a matrix $A\in\mathbb S^R_+$ such that

$$
\operatorname{tr}(A B_i)=f(B_i)\qquad\text{for every }i\in I.
$$

No rank-one or equivariance condition is imposed on $A$ or on the matrices $B_i$.

## Depends on

Finite-dimensional real affine subspaces and affine maps, positive-semidefinite matrices, and the trace pairing.

## Proof outline

Use the closed finite evaluation cone $\{(\operatorname{tr}(A B_i))_{i\in I}:A\in\mathbb S^R_+\}$. A separating linear functional would give coefficients $c_i$ such that $\sum_i c_iB_i$ is positive semidefinite but $\sum_i c_if(B_i)<0$. Add a sufficiently large nonnegative multiple of the zero witness $B_{i_0}$ and normalize the coefficients to an affine combination. This produces a matrix in $L\cap\mathbb S^R_+$ on which $f$ is negative, a contradiction.

## Sources

- OpenAI Math, commit [`3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6), [`OAI.AffinePSD.affine_slack_certificate`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/MatchingPSD/AffineCertificate.lean#L12-L49), a lemma checked with `leanprover/lean4:v4.34.1` and Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`.
