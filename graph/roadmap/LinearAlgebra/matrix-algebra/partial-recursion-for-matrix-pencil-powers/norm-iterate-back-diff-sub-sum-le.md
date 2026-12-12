# Truncated Newton extrapolation from backward differences

Let `f : ℕ → E` be a sequence in a
seminormed additive commutative group, `∇ = backDiff`, `j ≤ k` and `α, n : ℕ`. If
`‖∇ᵏ f (m) - ∇ᵏ f (α + k)‖ ≤ ε` for every `m ≥ α + k`, then
`‖∇ʲ f (α + j + n) - ∑_{r=0}^{k-j} C(n, r) ∇^{j+r} f (α + j + r)‖ ≤ C(n, k - j) ε`.

## Sources

- G. Nuel and J.-G. Dumas, arXiv:1006.3246v4 (2012), Section 3, proof of Proposition 10.
