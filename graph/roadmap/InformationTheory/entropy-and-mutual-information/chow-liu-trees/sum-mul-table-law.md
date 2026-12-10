# Marginals of the product of pair tables along a dependence forest

Let `τ` be a dependence
forest on a finite type `ι`, let `α i` be finite types, and let `μ i : α i → ℝ` and
`q j i : α j → α i → ℝ` be real functions such that `∑_a μ i a = 1` for every `i` and, whenever `j`
is the parent of `i`, `0 ≤ q j i a b` for all `a` and `b`, `∑_b q j i a b = μ j a` for every `a` and
`∑_a q j i a b = μ i b` for every `b`. Then for every `k : ι` and every `ψ : α k → ℝ`,
`∑_x ψ (x k) * τ.tableLaw μ q x = ∑_a ψ a * μ k a`, the sum over `x : ∀ i, α i`. For `ψ` the
indicator of a value `a`, the sum of `τ.tableLaw μ q x` over the `x` with `x k = a` is `μ k a`.

## Sources

- C. K. Chow and C. N. Liu, "Approximating discrete probability distributions with dependence trees", IEEE Trans. Inform. Theory 14 (1968), 462–467, form this product along a dependence tree from the second-order marginals of a joint law, as an approximating distribution; M. Ludwig, K. Dührkop and S. Böcker, "Bayesian networks for mass spectrometric metabolite identification via molecular fingerprints", Bioinformatics 34 (2018), i333–i340, Eq. (3), form it from pair tables given directly and use it as the joint law of a tree network. Neither states this result for arbitrary tables with consistent marginals.
