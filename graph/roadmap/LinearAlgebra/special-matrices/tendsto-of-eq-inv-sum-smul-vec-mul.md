# Convergence of the normalized linear map

Let `W` be a real square matrix on a nonempty
finite index type with positive entries, and let `u` have positive entries with `uᵀ W = r uᵀ`.
Then every sequence `x : ℕ → (ι → ℝ)` with `x(n + 1) = x(n)ᵀ W / ∑ₖ (x(n)ᵀ W)ₖ` for every `n`,
whose initial value has nonnegative entries with `∑ᵢ xᵢ(0) = 1`, satisfies `x(n) → u / ∑ᵢ uᵢ`
as `n → ∞`.

Dalmau (2017), Section 2, states this for the deterministic Moran model of quasispecies, whose
matrix `W = diag(f) M` has positive entries.

## Sources

- derived here from `MathlibExt.Probability.FiniteMarkovChainConvergence.tendsto_pow_apply`, applied to the stochastic matrix `P i j = W i j vⱼ / (r vᵢ)` built from a positive `v` with `W v = r v`; J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017), Section 2, the remark after Proposition 2.1.
