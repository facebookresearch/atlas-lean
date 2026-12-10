# Non Degenerate Embedding Of Mono

For simplicial sets `X, Y : SSet.{u}`, a monomorphism `f : X ⟶ Y`, and `n : ℕ`, the embedding
`X.nonDegenerate n ↪ Y.nonDegenerate n` sends `x` to the simplex `f.app _ x`. The image is
nondegenerate by `SSet.nonDegenerate_iff_of_mono`: a monomorphism preserves and reflects
nondegeneracy of every simplex. The map is injective because `f` is injective on simplices.
