# The double star

For `vol` normalised by `vol ω = 1` on the top wedge `ω` of an orthonormal
basis `b` (indexed by any finite linearly ordered type), starring twice on `⋀^k V` with Mathlib's
Hodge star `⋆ = exteriorPower.hodgeStar (innerₗ V) h vol hkl` (for any proof `h` of bijectivity)
multiplies by `(-1)^(k l)` for the complementary degree `l`. Mathlib lists this sign among the TODOs
of `exteriorPower.hodgeStar`; what is proved here is this Euclidean case (whose normalisation
implies `Δ = 1`).
