# Left eigenvectors in the simplex

Let `W` be a real square matrix on a nonempty finite
index type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected, and let `u` have positive entries with `uᵀ W = r uᵀ`. If `x` has nonnegative entries
with `∑ᵢ xᵢ = 1` and `xᵀ W = μ xᵀ` for a real `μ`, then `μ = r` and `x = u / ∑ᵢ uᵢ`.

## Sources

- derived here from `IsSupportIrreducible.eq_smul_of_mulVec_eq_smul` (pairing with a positive right eigenvector gives `μ = r`).
