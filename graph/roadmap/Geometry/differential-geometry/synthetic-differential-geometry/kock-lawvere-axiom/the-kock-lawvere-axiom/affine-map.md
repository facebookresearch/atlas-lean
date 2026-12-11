# Affine Map

For a coordinate `ε : E ⟶ R` on an object `E` with a closed structure, the affine map
`R ⊗ R ⟶ (ihom E).obj R` sends `(a, b)` to the function `e ↦ a + ε e * b`: it is the transpose
`curry (snd ≫ fst R R + (fst ≫ ε) * (snd ≫ snd R R))` of `(e, (a, b)) ↦ a + ε e * b`.
