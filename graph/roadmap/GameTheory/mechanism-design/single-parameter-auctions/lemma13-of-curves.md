# Dilation cutoff bounds and hybrid feasibility from an actual instance

Let buyer `i ∈ s`
have a concave continuous revenue curve `r i` on `[0, 1]` with `r i 0 ≥ 0` and `0 ≤ r i 1 ≤ 1`,
and let the input satisfy constraint (C2) in potential form for its value laws. For `ε ∈ (0,
1)`, `u* = R⁻¹(ε)`, and any tailoring quantiles `aa i ∈ [0, 1)`, the dilated instance
`dilateCurve (r i) (1 + ε) u* (aa i)` satisfies `ε²/16 ≤ δ* ≤ ε/2`, `u* < γ* ≤ 33/ε²`, and
`Cont(γ*) ∪ {F*}` satisfies (C2) at every price `p > 1`.

## Sources

- Jin, Lu, Qi, Tang and Xiao, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §5.1, Lemma 13 (Appendix E.1) states `ε²/32 ≤ δ* ≤ ε/2` and `u* ≤ γ* ≤ 33/ε²`; the stronger bounds `ε²/16 ≤ δ*` and `u* < γ*` proved here come from `slackParam_ge` and `uStar_lt_gammaStar` in `Preprocessing.lean`.
