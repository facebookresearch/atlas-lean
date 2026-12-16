# To Matrix eq

If `b` is a symplectic basis for an alternating form `B`, the matrix of `B` in the basis `b`
is `-Matrix.J ι R`. The sign comes from the conventions: here `B eᵢ fᵢ = 1`, while Mathlib's
`Matrix.J ι R = fromBlocks 0 (-1) 1 0` has the entry `-1` in the position of `(eᵢ, fᵢ)`.
