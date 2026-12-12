# Mem bp iff accept Count

A language `L` is in `BP C` if and only if there are a polynomial `p` with natural-number
coefficients and a decision problem `A ∈ C` such that for each input `x`, with `m = p(|x|)`,
`A` accepts the canonical encoding of `x` paired with at least two thirds of the `2^m` strings
of length `m` when `L x` is true, and at most one third of those strings when `L x` is false.
