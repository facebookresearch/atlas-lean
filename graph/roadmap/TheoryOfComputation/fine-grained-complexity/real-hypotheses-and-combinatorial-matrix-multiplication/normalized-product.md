# Normalized product

For `A : X → Z → NNReal` and `B : Y → Z → NNReal`,
`(A ∘ B)(x,y) = 𝔼_{z} A(x,z) * B(y,z)` is the average over the middle index,
and the normalized product is `D(x,y) = (A∘B)(x,y) / (𝔼[A] * 𝔼[B])`: the ratio
of the 2-path average between `x` and `y` to its random-case expectation. On
nonempty finite types with nonzero `A`, `B` the divisors are nonzero; values
on empty types or zero matrices are junk.

## Sources

- Z. Kelley, S. Lovett and R. Meka, "Explicit separations between randomized and deterministic Number-on-Forehead communication", ECCC TR23-124 (2023), arXiv:2308.12451, Section 2.3.
