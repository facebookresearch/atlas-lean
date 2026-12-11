# Upper density from mean-square bounds

Let `N` be a natural number and `b_j : ℕ → ℝ`, `j` in
a finite type `ι`, with `b_j(n) ≥ 0` for every `j` and every natural number `n`, such that for each
`j` the sum `∑_{p ∤ N} b_j(p) p^{-s}` over the primes `p ∤ N` converges for every `s > 1` and is at
most `-log (s - 1) + C_j` for some constant `C_j` and every `s > 1` close enough to `1`. Then for
`c > 0` the set of primes `p ∤ N` with `∑_j b_j(p) > c` has upper Dirichlet density at most
`|ι|/c`, in the sense of `UpperDensityLE`: for every `η' > |ι|/c`,
`(∑_{p ∈ X} p^{-s}) / (∑_p p^{-s}) ≤ η'`, both sums over primes, for every `s > 1` close enough
to `1`, where `X` is that set.

This is the density argument of Deligne–Serre's Proposition 5.5, applied there to
`b_σ(p) = |σ(a_p)|²` for the embeddings `σ` of the field of the eigenvalues, measured against
`∑_p p^{-s} = log (1/(s-1)) + O(1)` (`prime_sums_near_one`).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, Proposition 5.5 and its proof, pp. 519–520.
