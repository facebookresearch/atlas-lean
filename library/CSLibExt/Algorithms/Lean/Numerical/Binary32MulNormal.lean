/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.FloatingPoint
public import Mathlib.Data.Rat.Floor
public import MathlibExt.Data.Float.Model32
import MathlibExt.Data.Float.Model
import CSLibExt.Algorithms.Lean.Numerical.Binary32NormalRounding

/-!
# Core binary32 multiplication and rational nearest-even rounding

`Float32.Model.toRat?_mul` binds both actual operands to rational witnesses and proves agreement
with `fl 24` when the exact product's absolute value lies in the inclusive interval from the
smallest normal binary32 number to the largest finite one. All finite input encodings are
admitted, subnormals and signed zeros included; finiteness of the packed output follows from the
value equation. This is about Lean's bit model, not a hardware conformance claim.

In Lean 4.36.0, `Float32.Model.mul` unpacks its inputs, uses `UnpackedFloat.mul` with
`Format.binary32`, and packs the result. For two nonzero finite inputs, the unpacked operation
rounds their exact signed significand product, with the sum of their unpacked exponents. See
`Init/Data/Float/Model/Float32.lean` and `Unpacked/Operations/Mul.lean` in the same directory.

The proof follows that of `Float.Model.toRat?_mul` in
`CSLibExt.Algorithms.Lean.Numerical.FloatModel`. The unpacking bounds and the rounding step for
the binary32 format, shared with the binary32 addition proof, are those of
`CSLibExt.Algorithms.Lean.Numerical.Binary32NormalRounding`.
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

open Float.Model Float.Model.UnpackedFloat

private theorem abs_sign_value (s : Sign) (m : Nat) (e : Int) :
    |(s.apply m : Rat) * 2 ^ e| = (m : Rat) * 2 ^ e := by
  cases s <;>
    simp [Sign.apply, abs_mul, abs_of_pos (zpow_pos (by decide : (0 : Rat) < 2) e)]

/-- **Binary32 multiplication rounds the exact product in the normal range.** Suppose finite
core binary32 encodings $a,b$ represent rationals $x,y$. The inputs need not be normal.
If $2^{-126} \le |xy| \le (2^{24}-1)2^{104}$, core binary32 multiplication represents $xy$
rounded to 24 significant bits, to nearest with ties to even. Both bounds concern the exact
product and are inclusive. -/
public theorem _root_.Float32.Model.toRat?_mul (a b : Float32.Model) (x y : ℚ)
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ |x * y|)
    (hhi : |x * y| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.mul a b).toRat? = some (fl 24 (x * y)) := by
  rw [Float32.Model.toRat?_eq] at ha hb
  cases hua : a.unpack <;> cases hub : b.unpack <;>
    simp only [hua, hub] at ha hb <;> try contradiction
  all_goals
    simp only [Option.some.injEq] at ha hb
    subst x
    subst y
  case zero.zero s₁ s₂ =>
    simp only [zero_mul, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case zero.finite s₁ s₂ m e hm =>
    simp only [zero_mul, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case finite.zero s₁ m e hm s₂ =>
    simp only [mul_zero, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    have hv := mul_signed_value s₁ s₂ m₁ m₂ e₁ e₂
    have hl : (2 : Rat) ^ (-126 : Int) ≤ (m₁ * m₂ : Nat) * (2 : Rat) ^ (e₁ + e₂) := by
      rw [← abs_sign_value (s₁ * s₂), hv]
      exact hlo
    have hh : ((m₁ * m₂ : Nat) : Rat) * (2 : Rat) ^ (e₁ + e₂) ≤
        (2 ^ 24 - 1) * (2 : Rat) ^ (104 : Int) := by
      rw [← abs_sign_value (s₁ * s₂), hv]
      exact hhi
    have hmlo : 2 ^ 23 ≤ m₁ * m₂ := by
      by_contra hsmall
      have hsmall' : m₁ * m₂ < 2 ^ 23 := by omega
      have h₁ := (unpack_finite_bounds32 a s₁ m₁ e₁ hm₁ hua).2.2.2
      have h₂ := (unpack_finite_bounds32 b s₂ m₂ e₂ hm₂ hub).2.2.2
      have hm₁le : m₁ ≤ m₁ * m₂ := Nat.le_mul_of_pos_right _ hm₂
      have hm₂le : m₂ ≤ m₁ * m₂ := Nat.le_mul_of_pos_left _ hm₁
      have he₁ : e₁ = -149 := h₁.resolve_left (by omega)
      have he₂ : e₂ = -149 := h₂.resolve_left (by omega)
      have hsmallRat : ((m₁ * m₂ : Nat) : Rat) < 2 ^ (23 : Nat) := by exact_mod_cast hsmall'
      have hprod : ((m₁ * m₂ : Nat) : Rat) * (2 : Rat) ^ (-298 : Int) <
          (2 : Rat) ^ (-126 : Int) := by
        calc ((m₁ * m₂ : Nat) : Rat) * (2 : Rat) ^ (-298 : Int) <
            (2 : Rat) ^ (23 : Nat) * (2 : Rat) ^ (-298 : Int) :=
              mul_lt_mul_of_pos_right hsmallRat (two_zpow_pos _)
          _ = (2 : Rat) ^ (-275 : Int) := by
            rw [← zpow_natCast, ← zpow_add₀ (by decide : (2 : Rat) ≠ 0)]
            rfl
          _ < (2 : Rat) ^ (-126 : Int) :=
            zpow_right_strictMono₀ (by decide : (1 : Rat) < 2) (by decide)
      rw [he₁, he₂] at hl
      exact (not_lt_of_ge hl) hprod
    have h := roundWithAccuracy_normal32 (s₁ * s₂) (m₁ * m₂) (e₁ + e₂) hmlo hl hh
    rw [hv] at h
    simpa only [Float32.Model.mul, hua, hub, UnpackedFloat.mul] using h

end Cslib.Algorithms.Lean.FloatingPoint
