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
# Core binary32 addition and rational nearest-even rounding

`Float32.Model.toRat?_add` binds both actual operands to rational witnesses and proves agreement
with `fl 24` when the exact sum's absolute value lies in the inclusive interval from the smallest
normal binary32 number to the largest finite one. All finite input encodings are admitted,
subnormals and signed zeros included; finiteness of the packed output follows from the value
equation. This is about Lean's bit model, not a hardware conformance claim.

The format and operation are specified by `Format.binary32` and `Float32.Model.add` in Lean
4.36.0, `Init/Data/Float/Model/Format/Basic.lean` and `Init/Data/Float/Model/Float32.lean`.

The proof follows that of `Float.Model.toRat?_add` in
`CSLibExt.Algorithms.Lean.Numerical.FloatModel`: it aligns the exponents exactly, then normalizes
and rounds once. The packing and unpacking bounds and the rounding step for the binary32 format,
shared with the binary32 multiplication proof, are those of
`CSLibExt.Algorithms.Lean.Numerical.Binary32NormalRounding`.
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

open Float.Model Float.Model.UnpackedFloat

private theorem decreaseExponent_value (m : Nat) (e target : Int) :
    ((decreaseExponent m e target).1 : Rat) * 2 ^ (decreaseExponent m e target).2 =
      (m : Rat) * 2 ^ e := by
  simp only [decreaseExponent, Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [zpow_sub₀ (by decide : (2 : Rat) ≠ 0), zpow_natCast]
  field_simp

/-! ### Binary32 packing, unpacking and rounding -/

/-- A subnormal binary32 significand at the least exponent packs to a finite encoding with that
value. -/
private theorem toRat?_pack_subnormal32 (s : Sign) (m : Nat) (hm : 0 < m) (hhi : m < 2 ^ 23) :
    (Float32.Model.pack (.finite s m (-149) hm)).toRat? =
      some ((s.apply m : Rat) * 2 ^ (-149 : Int)) := by
  have hlog : m.log2 + 1 ≠ 24 := by
    have hh : m.log2 < 23 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_lt_of_lt_pow hm.ne' hhi
    omega
  have hz : BitVec.ofNat 23 m ≠ 0#23 := by
    intro h
    have hh := congrArg BitVec.toNat h
    have hmzero : m = 0 := by
      simpa only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt hhi] using hh
    exact hm.ne' hmzero
  rw [Float32.Model.toRat?_eq]
  norm_num [Float32.Model.unpack, Float32.Model.pack, UnpackedFloat.pack, UnpackedFloat.unpack,
    Format.exponentBias, Format.mantissaBits, hlog, hz, Nat.mod_eq_of_lt hhi,
    unpackSign_packComponents, sign_ofBitVec_toBitVec]
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg m) (by exact_mod_cast hhi)]

/-- Repacking the significand and exponent of a nonzero finite binary32 encoding gives its value. -/
private theorem toRat?_pack_decoded32 (f : Float32.Model) (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hu : f.unpack = .finite s m e hm) :
    (Float32.Model.pack (.finite s m e hm)).toRat? = some ((s.apply m : Rat) * 2 ^ e) := by
  obtain ⟨hmhi, helo, hehi, hn⟩ := unpack_finite_bounds32 f s m e hm hu
  by_cases hmlo : 2 ^ 23 ≤ m
  · exact toRat?_pack_normal32 s m e hm hmlo hmhi helo hehi
  · have he : e = -149 := hn.resolve_left hmlo
    subst e
    exact toRat?_pack_subnormal32 s m hm (by omega)

private theorem decreaseExponent_mantissa_ge32 (m : Nat) (e target : Int) (hm : 0 < m)
    (ht : target ≤ (m.log2 : Int) + e - 23) :
    2 ^ 23 ≤ (decreaseExponent m e target).1 := by
  have hn : 23 ≤ m.log2 + (e - target).toNat := by omega
  have hpow : 2 ^ 23 ≤ 2 ^ (m.log2 + (e - target).toNat) :=
    Nat.pow_le_pow_right (by decide) hn
  have hbase : 2 ^ m.log2 ≤ m := by
    rw [Nat.log2_eq_log_two]
    exact Nat.pow_log_le_self 2 hm.ne'
  simp only [decreaseExponent, Nat.shiftLeft_eq]
  rw [pow_add] at hpow
  exact hpow.trans (Nat.mul_le_mul_right _ hbase)

private theorem round_normal32 (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hlo : (2 : Rat) ^ (-126 : Int) ≤ m * (2 : Rat) ^ e)
    (hhi : (m : Rat) * 2 ^ e ≤ (2 ^ 24 - 1) * (2 : Rat) ^ (104 : Int)) :
    (Float32.Model.pack (UnpackedFloat.round Format.binary32 s m e)).toRat? =
      some (fl 24 ((s.apply m : Rat) * 2 ^ e)) := by
  let t := Format.binary32.targetExponent (totalExponent m e)
  let dm := decreaseExponent m e t
  obtain ⟨he, -⟩ := normal_exponent_bounds32 m hm e hlo hhi
  have ht : t ≤ (m.log2 : Int) + e - 23 := by
    dsimp [t]
    norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent, totalExponent]
    omega
  have hm' : 2 ^ 23 ≤ dm.1 := decreaseExponent_mantissa_ge32 m e t hm ht
  have hv : (dm.1 : Rat) * 2 ^ dm.2 = (m : Rat) * 2 ^ e :=
    decreaseExponent_value m e t
  have hs : (s.apply dm.1 : Rat) * 2 ^ dm.2 = (s.apply m : Rat) * 2 ^ e := by
    cases s <;> simp only [Sign.apply, Int.cast_neg, Int.cast_natCast, neg_mul]
    · exact congrArg Neg.neg hv
    · exact hv
  have h := roundWithAccuracy_normal32 s dm.1 dm.2 hm'
    (by simpa only [hv] using hlo) (by simpa only [hv] using hhi)
  rw [hs] at h
  simpa only [UnpackedFloat.round, dm, t] using h

/-- **Rational value of binary32 normalization.** If the absolute value of $m2^e$ lies between
$2^{-126}$ and $(2^{24}-1)2^{104}$, inclusive, normalizing the signed integer mantissa `m` at
exponent `e` and packing the result gives a finite binary32 value representing `fl 24` of
$m2^e$. -/
private theorem toRat?_pack_normalize32 (m : Int) (e : Int) (zs : Sign)
    (hlo : (2 : Rat) ^ (-126 : Int) ≤ |(m : Rat) * 2 ^ e|)
    (hhi : |(m : Rat) * 2 ^ e| ≤ (2 ^ 24 - 1) * (2 : Rat) ^ (104 : Int)) :
    (Float32.Model.pack (normalize Format.binary32 m e zs)).toRat? =
      some (fl 24 ((m : Rat) * 2 ^ e)) := by
  rcases lt_trichotomy m 0 with hn | hz | hp
  · have hm : 0 < (-m).toNat := by omega
    have hc : ((-m).toNat : Rat) = -(m : Rat) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ -m))
    have hv : |(m : Rat) * 2 ^ e| = ((-m).toNat : Rat) * 2 ^ e := by
      rw [hc, abs_of_neg (mul_neg_of_neg_of_pos (by exact_mod_cast hn) (two_zpow_pos e))]
      ring
    have hs : (Sign.negative.apply (-m).toNat : Rat) * 2 ^ e = (m : Rat) * 2 ^ e := by
      simp only [Sign.apply, Int.cast_neg, Int.cast_natCast, hc, neg_neg]
    have hr := round_normal32 .negative (-m).toNat e hm (by rwa [← hv]) (by rwa [← hv])
    rw [hs] at hr
    simpa only [normalize, Int.compare_eq_lt.mpr hn] using hr
  · subst m
    simp only [Int.cast_zero, zero_mul, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  · have hm : 0 < m.toNat := by omega
    have hc : (m.toNat : Rat) = (m : Rat) := by
      exact_mod_cast (Int.toNat_of_nonneg hp.le)
    have hv : |(m : Rat) * 2 ^ e| = (m.toNat : Rat) * 2 ^ e := by
      rw [hc, abs_of_pos (mul_pos (by exact_mod_cast hp) (two_zpow_pos e))]
    have hr := round_normal32 .positive m.toNat e hm (by rwa [← hv]) (by rwa [← hv])
    simpa only [normalize, Int.compare_eq_gt.mpr hp, Sign.apply, Int.cast_natCast, hc] using hr

/-- The value of a nonzero finite binary32 encoding is a 24-bit float, so `fl 24` fixes it. -/
private theorem fl_decoded32 (f : Float32.Model) (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hu : f.unpack = .finite s m e hm) :
    fl 24 ((s.apply m : Rat) * 2 ^ e) = (s.apply m : Rat) * 2 ^ e := by
  have hb := (unpack_finite_bounds32 f s m e hm hu).1
  apply fl_eq_self (by decide)
  refine ⟨s.apply m, e, ?_, rfl⟩
  cases s <;> simpa [Sign.apply] using (show (m : Int) < 2 ^ 24 by exact_mod_cast hb)

/-- **Binary32 addition rounds the exact sum in the normal range.** Suppose finite core binary32
encodings $a,b$ represent rationals $x,y$; they may be subnormal encodings or signed zeros. If
$2^{-126} \le |x+y| \le (2^{24}-1)2^{104}$, then core binary32 addition represents $x+y$ rounded
to 24 significant bits, to nearest with ties to even. The bounds apply to the exact sum. -/
public theorem _root_.Float32.Model.toRat?_add (a b : Float32.Model) (x y : ℚ)
    (ha : a.toRat? = some x) (hb : b.toRat? = some y)
    (hlo : (2 : ℚ) ^ (-126 : ℤ) ≤ |x + y|)
    (hhi : |x + y| ≤ (2 ^ (24 : ℕ) - 1) * (2 : ℚ) ^ (104 : ℤ)) :
    (Float32.Model.add a b).toRat? = some (fl 24 (x + y)) := by
  rw [Float32.Model.toRat?_eq] at ha hb
  cases hua : a.unpack <;> cases hub : b.unpack <;>
    simp only [hua, hub] at ha hb <;> try contradiction
  all_goals
    simp only [Option.some.injEq] at ha hb
    subst x
    subst y
  case zero.zero s₁ s₂ =>
    simp only [zero_add, abs_zero] at hlo
    exact False.elim ((not_le_of_gt (two_zpow_pos _)) hlo)
  case zero.finite s₁ s₂ m e hm =>
    have hv := toRat?_pack_decoded32 b s₂ m e hm hub
    have hf := fl_decoded32 b s₂ m e hm hub
    simpa only [Float32.Model.add, hua, hub, UnpackedFloat.add, zero_add, hf] using hv
  case finite.zero s₁ m e hm s₂ =>
    have hv := toRat?_pack_decoded32 a s₁ m e hm hua
    have hf := fl_decoded32 a s₁ m e hm hua
    simpa only [Float32.Model.add, hua, hub, UnpackedFloat.add, add_zero, hf] using hv
  case finite.finite s₁ m₁ e₁ hm₁ s₂ m₂ e₂ hm₂ =>
    let t := min e₁ e₂
    let M := s₁.apply (decreaseExponent m₁ e₁ t).1 + s₂.apply (decreaseExponent m₂ e₂ t).1
    have hv : (M : Rat) * 2 ^ t =
        (s₁.apply m₁ : Rat) * 2 ^ e₁ + (s₂.apply m₂ : Rat) * 2 ^ e₂ := by
      dsimp [M]
      rw [Int.cast_add, add_mul,
        decreaseExponent_signed_value s₁ m₁ e₁ t (min_le_left _ _),
        decreaseExponent_signed_value s₂ m₂ e₂ t (min_le_right _ _)]
    have h := toRat?_pack_normalize32 M t .positive (by rwa [hv]) (by rwa [hv])
    rw [hv] at h
    simpa only [Float32.Model.add, hua, hub, UnpackedFloat.add, M, t] using h

end Cslib.Algorithms.Lean.FloatingPoint
