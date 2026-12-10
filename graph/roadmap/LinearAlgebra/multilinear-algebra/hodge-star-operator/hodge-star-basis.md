# The star of a basis wedge

For `vol` normalised by `vol ω = 1` on the top wedge `ω` of an
orthonormal basis `b` (indexed by any finite linearly ordered type), Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity) sends the
basis wedge indexed by an increasing `k`-subset `I` to the signed basis wedge indexed by the
complement of `I`, the sign being that of the permutation listing `I` before its complement. The
complement is formed with the degree equation `l + k = Fintype.card ι`, derived from `hkl`.
