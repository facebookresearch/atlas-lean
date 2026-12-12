# Depth drops by one modulo a nonzerodivisor

**Depth drops by one modulo a nonzerodivisor** (Stacks, Tag 090R, Lemma 10.72.7,
part (1)). Let `R` be a Noetherian local ring, `M` a nonzero finitely generated `R`-module and
`x` an element of the maximal ideal that is a nonzerodivisor on `M`. Then
`IsLocalRing.depth (M / x M) + 1 = IsLocalRing.depth M`, as an equality in `ℕ∞`.

Here depth is Mathlib's `Ext`-based `IsLocalRing.depth`, which for these modules equals the
supremum of the lengths of regular sequences in the maximal ideal
(`IsLocalRing.depth_eq_sSup_length_isRegular`), the definition used in the source. The module
`M / x M` is `QuotSMulTop x M`.
