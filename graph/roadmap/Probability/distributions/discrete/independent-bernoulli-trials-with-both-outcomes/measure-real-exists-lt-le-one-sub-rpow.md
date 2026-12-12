# The mean number of trials overestimates the chance of a success

Let `P` be a
probability measure, let `ξ₀, ξ₁, …` be independent measurable random variables with values in
`Bool` (the trials), each `true` (a success) with probability `p < 1`, and let `K` be a
measurable random variable with values in `ℕ` (the number of trials) and finite mean `E[K]`,
independent of the whole sequence `(ξ i)`. Then a success occurs among the first `K` trials with
probability at most `1 - (1 - p)^{E[K]}`.
