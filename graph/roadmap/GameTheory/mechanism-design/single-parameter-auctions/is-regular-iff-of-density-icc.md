# Regularity and virtual values, compact case

Let μ be a probability law, `a < b`, and `g`
continuous on `[a, b]` and positive on `(a, b)`. Assume its integral from `a` to `b` is one and
the inclusive survival probability satisfies `S(p) = 1 - ∫ₐᵖ g` for `p ∈ [a, b]`. The law is
regular, that is, its raw revenue curve is concave on `(0, 1]`, if and only if the virtual value
`p ↦ p - S(p)/g(p)` is nondecreasing on `(a, b)`. With the half-line case, this is
Proposition 5.3 of Unit 5 of the repository's course on simple versus optimal mechanisms.

## Sources

- Jin, Lu, Qi, Tang and Xiao, “Tight approximation ratio of anonymous pricing” (arXiv:1811.00763v1), §§2.2–2.3, define regularity by a nondecreasing virtual value and state, as a standard fact, that it is equivalent to a continuous concave revenue-quantile curve on `[0, 1]`. The equivalence for a density on an interval, with concavity on `(0, 1]`, is proved here.
