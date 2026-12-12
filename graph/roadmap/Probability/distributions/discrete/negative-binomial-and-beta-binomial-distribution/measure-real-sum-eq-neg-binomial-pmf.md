# Independent geometric counts sum to a negative binomial count

Let `μ` be a probability
measure and `G : ℕ → Ω → ℕ` measurable, mutually independent counts with
`μ.real (G i ⁻¹' {d}) = (1 - p) ^ d * p` for every `i` and `d`, for a real `p`. Then for natural
numbers `N` and `n`, `μ.real {ω | ∑ i ∈ range N, G i ω = n} = negBinomialPMF N p n`.

## Sources

- N. L. Johnson, A. W. Kemp and S. Kotz, *Univariate Discrete Distributions*, 3rd ed., Wiley (2005), Chapter 5, "Negative Binomial Distribution", pp. 208–250.
