# Norm eta pow mul im pow le

An explicit upper bound for `‖η(τ)‖ ^ 24 (Im τ) ^ 6 = ‖Δ(τ)‖ (Im τ) ^ 6` on the whole upper
half-plane, where `Δ = η ^ 24 = (2π) ^ (-12) (g₂ ^ 3 - 27 g₃ ^ 2)` is Mathlib's
`ModularForm.discriminant`: for every `τ` in the upper half-plane,
`‖η(τ)‖ ^ 24 (Im τ) ^ 6 ≤ 1 / 64`. It follows from the bound on the fundamental domain
(`ModularGroup.fd`) and the `SL(2, ℤ)`-invariance of `‖η(τ)‖ ^ 24 (Im τ) ^ 6`
(`MetaMathlibExt.discriminant_im_pow_six_invariant`). The constant `1 / 64` is explicit and not
optimal.
