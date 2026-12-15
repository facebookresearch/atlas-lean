# Is Minkowski Reduced

A real `g × g` matrix `Y` is **reduced in the sense of Minkowski** when, with zero-based
indices `Fin g = {0, …, g - 1}`, for every `k` and every `ξ ∈ ℤ^g` with
`gcd(ξ_j : k ≤ j < g) = 1`, the quadratic form `Q(ξ) = ᵗξ Y ξ` is at least `Y_{k,k}`.

For the Gram matrix `Y` of a basis `b₁, …, b_g` of a lattice, `Q(ξ) = ‖ξ₁ b₁ + ⋯ + ξ_g b_g‖²` and
`Y_{k,k} = ‖b_k‖²`, so this is the condition of Nguyen–Stehlé's Lemma 2.2.1, which characterizes
the Minkowski-reduced bases; Barnes writes it as (2.1) for the form `Q`. No sign condition on
the entries `Y_{k,k+1}` is included.

## Sources

- P. Q. Nguyen and D. Stehlé, *Low-dimensional lattice basis reduction revisited*, ACM Trans. Algorithms 5 (2009), §2.2, Lemma 2.2.1, p. 6; E. S. Barnes, *Minkowski's fundamental inequality for reduced positive quadratic forms*, J. Austral. Math. Soc. Ser. A 26 (1978), 46–52, §2, (2.1), p. 47.
