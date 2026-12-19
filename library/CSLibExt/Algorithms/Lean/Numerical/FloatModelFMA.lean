/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatModel

/-!
# Core binary64 fused multiply-add in the normal range

For three finite core binary64 operands, including signed zeros and subnormals, the packed
fused multiply-add represents `fl 53` of the exact rational product plus addend when its
absolute value is between $2^{-1022}$ and $(2^{53}-1)2^{971}$, inclusive. The proof uses
exact exponent alignment before normalizing, and the addition and multiplication
correctness theorems when an operand is zero. This is about Lean's bit model, not hardware.

## References

* Julia M. Himmel, Lean 4 v4.36.0, `Float.Model.fma` in `Init/Data/Float/Model/Float.lean`.
  https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Float/Model/Float.lean#L109-L113
* Gaëtan Serré, Lean 4 v4.36.0, `Float.Model.UnpackedFloat.fma`, finite-input branches.
  https://github.com/leanprover/lean4/blob/v4.36.0/src/Init/Data/Float/Model/Unpacked/Operations/Fma.lean#L38-L55
* IEEE Standard for Floating-Point Arithmetic, IEEE Std 754-2019, §5.4.1 (`fusedMultiplyAdd`).
  https://doi.org/10.1109/IEEESTD.2019.8766229
* The all-nonzero case adapts the exponent-alignment and normalization argument of
  `Float.Model.toRat?_add` in `CSLibExt.Algorithms.Lean.Numerical.FloatModel`.
-/

namespace Float.Model

open UnpackedFloat Cslib.Algorithms.Lean.FloatingPoint

/-- **Binary64 fused multiply-add rounds the exact result once in the normal range.**
For binary64 model operands with rational values $x$, $y$, and $z$ (including subnormal
encodings and either sign of zero), if $2^{-1022} \le |xy+z| \le (2^{53}-1)2^{971}$,
`Float.Model.fma` returns a finite value representing $\mathrm{fl}_{53}(xy+z)$:
rounding to 53 significant bits, to nearest with ties to even, without separately rounding
the product. The bounds apply to the exact final value, not to the product.

Source: Lean 4 v4.36.0, `Float.Model.fma` and the finite-input branches of
`Float.Model.UnpackedFloat.fma`; IEEE Std 754-2019, §5.4.1 (`fusedMultiplyAdd`). -/
public theorem toRat?_fma (a b c : Float.Model) (x y z : Rat)
    (hx : a.toRat? = some x) (hy : b.toRat? = some y) (hz : c.toRat? = some z)
    (hlo : (2 : Rat) ^ (-1022 : Int) ≤ |x * y + z|)
    (hhi : |x * y + z| ≤ (2 ^ 53 - 1) * (2 : Rat) ^ (971 : Int)) :
    (Float.Model.fma a b c).toRat? = some (fl 53 (x * y + z)) := by
  rw [toRat?_eq] at hx hy hz
  cases ha : a.unpack <;> cases hb : b.unpack <;> cases hc : c.unpack <;>
    simp only [ha, hb, hc] at hx hy hz <;> try contradiction
  all_goals
    simp only [Option.some.injEq] at hx hy hz
    subst x
    subst y
    subst z
    try simp only [zero_mul, mul_zero, zero_add, add_zero, abs_zero] at hlo hhi ⊢
  case zero.zero.zero | zero.finite.zero | finite.zero.zero =>
    exact ((not_le_of_gt (two_zpow_pos _)) hlo).elim
  case zero.zero.finite | zero.finite.finite =>
    have h := toRat?_add a c 0 _ (by rw [toRat?_eq, ha]) (by rw [toRat?_eq, hc])
      (by simpa only [zero_add] using hlo) (by simpa only [zero_add] using hhi)
    simpa only [Float.Model.fma, Float.Model.add, ha, hb, hc, UnpackedFloat.fma,
      UnpackedFloat.add, zero_add] using h
  case finite.zero.finite =>
    have h := toRat?_add b c 0 _ (by rw [toRat?_eq, hb]) (by rw [toRat?_eq, hc])
      (by simpa only [zero_add] using hlo) (by simpa only [zero_add] using hhi)
    simpa only [Float.Model.fma, Float.Model.add, ha, hb, hc, UnpackedFloat.fma,
      UnpackedFloat.add, zero_add] using h
  case finite.finite.zero =>
    have h := toRat?_mul a b _ _ (by rw [toRat?_eq, ha]) (by rw [toRat?_eq, hb]) hlo hhi
    simpa only [Float.Model.fma, Float.Model.mul, ha, hb, hc, UnpackedFloat.fma,
      UnpackedFloat.mul] using h
  case finite.finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ s₃ m₃ e₃ hm₃ =>
    let t := min (e₁ + e₂) e₃
    let m := (s₁ * s₂).apply (decreaseExponent (m₁ * m₂) (e₁ + e₂) t).1 +
      s₃.apply (decreaseExponent m₃ e₃ t).1
    have hv : (m : Rat) * 2 ^ t =
        ((s₁.apply m₁ : Rat) * 2 ^ e₁) * ((s₂.apply m₂ : Rat) * 2 ^ e₂) +
          (s₃.apply m₃ : Rat) * 2 ^ e₃ := by
      dsimp only [m]
      rw [Int.cast_add, add_mul,
        decreaseExponent_signed_value (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) t (min_le_left _ _),
        decreaseExponent_signed_value s₃ m₃ e₃ t (min_le_right _ _),
        mul_signed_value]
    have h := toRat?_pack_normalize m t .positive (by rwa [hv]) (by rwa [hv])
    rw [hv] at h
    simpa only [Float.Model.fma, ha, hb, hc, UnpackedFloat.fma, m, t] using h

end Float.Model
