# The star of the volume form is `1`

For `vol` normalised by `vol ω = 1` on the top wedge `ω`
of an orthonormal basis `b` (indexed by any finite linearly ordered type), Mathlib's Hodge star
`⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity) sends `ω` to
`1 : ⋀^0 V`; it follows by starring `1` twice.
