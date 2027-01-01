# A linear bound for the Mertens function

For every real `x ≥ 0`, the Mertens function
`M(x) = ∑_{1 ≤ k ≤ x} μ(k)` (`mertensSum`) satisfies `|M(x)| ≤ 0.0038 x + 204000`. The right-hand
side is smaller than `0.3 x`, the bound of
`MetaMathlibExt.BalazardBordelles.abs_mertensSum_le_three_tenths` for `x ≥ 40`, exactly when
`x > 204000 / 0.2962` (about `688724`).
