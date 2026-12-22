# Invariant Compression mul Vec eq smul iff

Let `P`, `D`, and `χ` be finite real matrices with `D` positive definite, `χ` of full
column rank (injective `mulVec`), and `P * χ = χ * Λ`. Write `P_c` for the weighted
compression. For any real `a` and any column vector `x`, `P_c *ᵥ x = a • x` if and only if
`P *ᵥ (χ *ᵥ x) = a • (χ *ᵥ x)`. Full column rank ensures that a nonzero `x` lifts to a
nonzero vector on the invariant column space.
