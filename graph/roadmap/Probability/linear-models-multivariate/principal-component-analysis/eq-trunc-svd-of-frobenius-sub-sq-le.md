# Eckart–Young, uniqueness

Let the `k`-th singular value of `A` be strictly smaller than
each earlier one, `σₖ < σᵢ` for `i < k` (for `k ≥ 1`, the gap `σₖ < σₖ₋₁`, counting from `σ₀`).
Then the truncated SVD `truncSVD A k` is the only matrix of rank at most `k` whose squared
Frobenius distance from `A` is at most `∑_{k ≤ i < n} σᵢ²`: it is the unique best rank-`k`
approximation of `A` in the Frobenius norm.

Proof: the kernel weights of a best approximation `B` leave no mass on the first `k` right
singular vectors, so the kernel of `B` is spanned by the others, and `B` agrees with `A` on the
first `k`.
