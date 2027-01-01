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
/-!
# Rounding to the binary32 format in the normal range

The packing, unpacking and rounding steps for Lean's bit model of the binary32 format
(`Format.binary32`, `Float32.Model`) that the proofs of `Float32.Model.toRat?_add` in
`CSLibExt.Algorithms.Lean.Numerical.Binary32AddNormal` and `Float32.Model.toRat?_mul` in
`CSLibExt.Algorithms.Lean.Numerical.Binary32MulNormal` share, with the format-independent residual
and nearest-even rounding arguments they rest on. Those arguments repeat private lemmas of
`MathlibExt.Data.Float.Model` and `CSLibExt.Algorithms.Lean.Numerical.FloatModel` and stay private
here.

## Main statements

* `toRat?_pack_normal32` and `unpack_finite_bounds32`: a normal significand and exponent pack to a
  finite encoding with that value, and the significand and exponent of a finite encoding are in
  range.
* `normal_exponent_bounds32`: the exponent range of a value in the normal binary32 range.
* `roundWithAccuracy_normal32`: for an exact input with at least 24 significand bits, rounding a
  value in the normal range packs to a finite encoding of that value rounded to 24 significant
  bits, to nearest with ties to even.
* `unpackSign_packComponents` and `sign_ofBitVec_toBitVec`: the sign bit of a packed encoding.
-/

namespace Cslib.Algorithms.Lean.FloatingPoint

open Float.Model Float.Model.UnpackedFloat

/-! ### Format-independent arguments

The residual bits and nearest-even rounding, the exponent of `m * 2 ^ e` and the sign field, as in
`MathlibExt.Data.Float.Model` and `CSLibExt.Algorithms.Lean.Numerical.FloatModel`, whose versions
of the residual and rounding arguments are private. -/

/-- The fractional residual after the integral mantissa is recorded by the two core bits. -/
private def HasResidual (x : Rat) (em : ExtendedMantissa) : Prop :=
  (em.mantissa : Rat) ≤ x ∧ x < em.mantissa + 1 ∧
  em.roundBit = decide ((1 : Rat) / 2 ≤ x - em.mantissa) ∧
  em.stickyBit = decide (x - em.mantissa ≠ 0 ∧ x - em.mantissa ≠ 1 / 2)

private theorem hasResidual_exact (m : Nat) :
    HasResidual (m : Rat) (ExtendedMantissa.ofMantissaAndAccuracy m .exact) := by
  simp [HasResidual, ExtendedMantissa.ofMantissaAndAccuracy]

private theorem hasResidual_bits {x : Rat} {em : ExtendedMantissa}
    (h : HasResidual x em) :
    (em.roundBit || em.stickyBit) = decide (x - em.mantissa ≠ 0) := by
  rw [h.2.2.1, h.2.2.2]
  by_cases hz : x - em.mantissa = 0
  · simp [hz]
  by_cases hh : x - em.mantissa = 1 / 2
  · simp [hh]
  simp only [ne_eq, hz, hh, not_false_eq_true, and_self, decide_true, Bool.or_true]

private theorem hasResidual_shiftRightOne {x : Rat} {em : ExtendedMantissa}
    (h : HasResidual x em) : HasResidual (x / 2) em.shiftRightOne := by
  have hb := hasResidual_bits h
  obtain ⟨m, r, s⟩ := em
  obtain ⟨hlo, hhi, hr, hs⟩ := h
  change (m : Rat) ≤ x at hlo
  change x < (m : Rat) + 1 at hhi
  have hm : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases hm with hm | hm
  · have hd : (m : Rat) = 2 * (m / 2 : Nat) := by
      exact_mod_cast (show m = 2 * (m / 2) by omega)
    refine ⟨by dsimp [ExtendedMantissa.shiftRightOne]; linarith,
      by dsimp [ExtendedMantissa.shiftRightOne]; linarith, ?_, ?_⟩
    · have hlt : ¬(1 : Rat) / 2 ≤ x / 2 - (m / 2 : Nat) := by linarith
      simp only [ExtendedMantissa.shiftRightOne, hm, hlt, decide_false]
      decide
    · change (r || s) = decide (x / 2 - (m / 2 : Nat) ≠ 0 ∧
        x / 2 - (m / 2 : Nat) ≠ 1 / 2)
      rw [hb]
      congr 1
      apply propext
      constructor
      · intro hz
        constructor <;> intro he <;> apply hz <;> linarith
      · intro hz he
        apply hz.1
        linarith
  · have hd : (m : Rat) = 2 * (m / 2 : Nat) + 1 := by
      exact_mod_cast (show m = 2 * (m / 2) + 1 by omega)
    refine ⟨by dsimp [ExtendedMantissa.shiftRightOne]; linarith,
      by dsimp [ExtendedMantissa.shiftRightOne]; linarith, ?_, ?_⟩
    · have hle : (1 : Rat) / 2 ≤ x / 2 - (m / 2 : Nat) := by linarith
      simp only [ExtendedMantissa.shiftRightOne, hm, hle, decide_true]
      decide
    · change (r || s) = decide (x / 2 - (m / 2 : Nat) ≠ 0 ∧
        x / 2 - (m / 2 : Nat) ≠ 1 / 2)
      rw [hb]
      congr 1
      apply propext
      constructor
      · intro hz
        constructor <;> intro he <;> apply hz <;> linarith
      · intro hz he
        apply hz.2
        linarith

private theorem hasResidual_shiftRight (m n : Nat) :
    HasResidual ((m : Rat) / 2 ^ n)
      (ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> n) := by
  change HasResidual _ (n.repeat ExtendedMantissa.shiftRightOne _)
  induction n with
  | zero => simpa [Nat.repeat] using hasResidual_exact m
  | succ n ih =>
    simpa [Nat.repeat, pow_succ, div_mul_eq_div_div] using
      hasResidual_shiftRightOne ih

private theorem log_nat_mul_two_zpow (m : Nat) (hm : 0 < m) (e : Int) :
    Int.log 2 ((m : Rat) * 2 ^ e) = (m.log2 : Int) + e := by
  have hm' : (0 : Rat) < m := by exact_mod_cast hm
  have hp := zpow_pos (by decide : (0 : Rat) < 2) e
  have hlo : (2 : Rat) ^ m.log2 ≤ m := by
    exact_mod_cast (Nat.log2_eq_log_two (n := m) ▸ Nat.pow_log_le_self 2 hm.ne')
  have hhi : (m : Rat) < 2 ^ (m.log2 + 1) := by
    exact_mod_cast (Nat.log2_eq_log_two (n := m) ▸ Nat.lt_pow_succ_log_self (by decide : 1 < 2) m)
  have hl : (2 : Rat) ^ ((m.log2 : Int) + e) ≤ m * 2 ^ e := by
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    exact mul_le_mul_of_nonneg_right hlo hp.le
  have hu : (m : Rat) * 2 ^ e < 2 ^ ((m.log2 : Int) + e + 1) := by
    calc (m : Rat) * 2 ^ e < 2 ^ (m.log2 + 1) * 2 ^ e := mul_lt_mul_of_pos_right hhi hp
      _ = 2 ^ ((m.log2 : Int) + e + 1) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        congr 1
        push_cast
        ring
  have hpos := mul_pos hm' hp
  have h₁ := (Int.zpow_le_iff_le_log (by decide : 1 < 2) hpos).mp hl
  have h₂ := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) hpos).mp hu
  omega

/-- **The sign field of a packed encoding.** For a floating-point format, a sign $s$, an exponent
field and a significand field, the sign bit unpacked from the encoding packed from these three
components is the one-bit encoding of $s$: $1$ if $s$ is negative and $0$ if it is positive. -/
public theorem unpackSign_packComponents {spec : Format} {s ev mv} :
    UnpackedFloat.unpackSign (UnpackedFloat.packComponents spec s ev mv) = s.toBitVec := by
  ext i hi
  have hi' : i = 0 := by omega
  subst i
  simp [UnpackedFloat.unpackSign, UnpackedFloat.packComponents,
    BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, BitVec.getElem_append]

/-- **A sign is recovered from its bit.** For a sign $s$, the sign read from the one-bit encoding
of $s$ is $s$. -/
public theorem sign_ofBitVec_toBitVec (s : UnpackedFloat.Sign) :
    Sign.ofBitVec s.toBitVec = s := by
  cases s <;> decide

private theorem roundedMantissa_eq_rne {x : Rat} {em : ExtendedMantissa}
    (h : HasResidual x em) : (em.roundedMantissa : Int) = rne x := by
  have hf : Int.floor x = em.mantissa :=
    Int.floor_eq_iff.mpr (by simpa using And.intro h.1 h.2.1)
  obtain ⟨m, r, s⟩ := em
  obtain ⟨hlo, hhi, hr, hs⟩ := h
  simp only at hf hr hs
  rw [rne, hf]
  simp only [Int.cast_natCast]
  cases r <;> cases s <;>
    simp only [ExtendedMantissa.roundedMantissa, ExtendedMantissa.accuracy,
      Accuracy.roundToNearestEven, Nat.cast_add, Nat.cast_one]
  · have hlt := lt_of_not_ge (of_decide_eq_false hr.symm)
    rw [ite_eq_left hlt]
  · have hlt := lt_of_not_ge (of_decide_eq_false hr.symm)
    rw [ite_eq_left hlt]
  · have hge := of_decide_eq_true hr.symm
    have hnot := of_decide_eq_false hs.symm
    have hh : x - m = 1 / 2 := by
      by_contra hn
      exact hnot ⟨by linarith, hn⟩
    rw [hh, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    simp only [Int.even_natCast, Nat.even_iff]
    split_ifs with he
    · simp [he]
    · have he' : m % 2 = 1 := by omega
      simp [he']
  · have hge := of_decide_eq_true hr.symm
    have hne := (of_decide_eq_true hs.symm).2
    rw [ite_eq_right (by linarith), ite_eq_left (by exact lt_of_le_of_ne hge (Ne.symm hne))]

private theorem rounded_shift_eq_rne (m n : Nat) :
    ((ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> n).roundedMantissa : Int) =
      rne ((m : Rat) / 2 ^ n) :=
  roundedMantissa_eq_rne (hasResidual_shiftRight m n)

private theorem rne_unique {x : Rat} {k : Int}
    (hk : |(k : Rat) - x| ≤ 1 / 2)
    (he : |(k : Rat) - x| = 1 / 2 → Even k) : rne x = k := by
  have hr := abs_rne_sub_le_half x
  obtain ⟨hk₁, hk₂⟩ := abs_le.mp hk
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  rcases lt_trichotomy (rne x) k with hlt | heq | hgt
  · have hgap : (rne x : Rat) + 1 ≤ k := by exact_mod_cast hlt
    have hdist : |(rne x : Rat) - x| = 1 / 2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hkdist : |(k : Rat) - x| = 1 / 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have he₁ := Int.even_iff.mp (even_rne_of_abs_sub_eq_half hdist)
    have he₂ := Int.even_iff.mp (he hkdist)
    have hdiff : (k : Rat) = rne x + 1 := by linarith
    have hdiff' : k = rne x + 1 := by exact_mod_cast hdiff
    omega
  · exact heq
  · have hgap : (k : Rat) + 1 ≤ rne x := by exact_mod_cast hgt
    have hdist : |(rne x : Rat) - x| = 1 / 2 := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hkdist : |(k : Rat) - x| = 1 / 2 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have he₁ := Int.even_iff.mp (even_rne_of_abs_sub_eq_half hdist)
    have he₂ := Int.even_iff.mp (he hkdist)
    have hdiff : (rne x : Rat) = k + 1 := by linarith
    have hdiff' : rne x = k + 1 := by exact_mod_cast hdiff
    omega

private theorem rne_neg (x : Rat) : rne (-x) = -rne x := by
  have hd : |((-rne x : Int) : Rat) - -x| = |(rne x : Rat) - x| := by
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
  apply rne_unique
  · rw [hd]
    exact abs_rne_sub_le_half x
  · intro h
    exact (even_rne_of_abs_sub_eq_half (hd ▸ h)).neg

private theorem fl_neg (p : Nat) (x : Rat) : fl p (-x) = -fl p x := by
  simp [fl, ulpExp, neg_div, rne_neg]

/-! ### Binary32 packing, unpacking and rounding -/

/-- **Packing a normal binary32 value.** Let $s$ be a sign, $m$ a natural number with
$2^{23} \le m < 2^{24}$ and $e$ an integer with $-149 \le e \le 104$. The binary32 encoding packed
from the finite value with sign $s$, significand $m$ and exponent $e$ is finite and represents the
rational number $\pm m \cdot 2^e$, with the sign $s$. -/
public theorem toRat?_pack_normal32 (s : Sign) (m : Nat) (e : Int) (hm : 0 < m)
    (hlo : 2 ^ 23 ≤ m) (hhi : m < 2 ^ 24) (he₁ : -149 ≤ e) (he₂ : e ≤ 104) :
    (Float32.Model.pack (.finite s m e hm)).toRat? = some ((s.apply m : Rat) * 2 ^ e) := by
  have hlog : m.log2 = 23 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_eq_of_pow_le_of_lt_pow hlo hhi
  have hbmax : BitVec.ofNat 8 (e + 127 + 23).toNat ≠ -1#8 := by
    intro h
    have ht := congrArg BitVec.toNat h
    norm_num at ht
    omega
  have hbzero : BitVec.ofNat 8 (e + 127 + 23).toNat ≠ 0#8 := by
    intro h
    have ht := congrArg BitVec.toNat h
    norm_num at ht
    omega
  rw [Float32.Model.toRat?_eq]
  simp only [Float32.Model.unpack, Float32.Model.pack, UInt32.toBitVec_ofBitVec,
    UnpackedFloat.pack, hlog, Format.binary32, Format.exponentBias, Format.mantissaBits]
  have hb' : ¬255 ≤ (e + 127 + 23).toNat := by omega
  norm_num [hb', UnpackedFloat.unpack, unpackSign_packComponents, sign_ofBitVec_toBitVec,
    hbmax, hbzero, Format.exponentBias]
  have hor : 8388608 ||| m % 8388608 = 8388608 + m % 8388608 := by
    simpa using (Nat.two_pow_add_eq_or_of_lt
      (i := 23) (Nat.mod_lt m (by decide : 0 < 2 ^ 23)) 1).symm
  have hm' : 8388608 ||| m % 8388608 = m := by
    rw [hor]
    norm_num at hlo hhi
    omega
  have he' : max (e + 127 + 23) 0 % 256 - 150 = e := by omega
  rw [hm', he']

/-- **The significand and exponent of a finite binary32 encoding.** If a binary32 encoding unpacks
to the finite value with sign $s$, significand $m > 0$ and exponent $e$, then $m < 2^{24}$ and
$-149 \le e \le 104$, and $2^{23} \le m$ unless $e = -149$. -/
public theorem unpack_finite_bounds32 (f : Float32.Model) (s : Sign) (m : Nat) (e : Int)
    (hm : 0 < m) (hu : f.unpack = .finite s m e hm) :
    m < 2 ^ 24 ∧ -149 ≤ e ∧ e ≤ 104 ∧ (2 ^ 23 ≤ m ∨ e = -149) := by
  have hmv : (UnpackedFloat.unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat <
      2 ^ 23 := BitVec.isLt _
  have hev : (UnpackedFloat.unpackExponent (spec := Format.binary32) f.toBits.toBitVec).toNat <
      256 := BitVec.isLt _
  unfold Float32.Model.unpack UnpackedFloat.unpack at hu
  dsimp only at hu
  split_ifs at hu <;> cases hu
  · rename_i hmax hz hn
    norm_num [hz, Format.exponentBias]
    omega
  · rename_i hmax hz
    rw [← BitVec.toNat_inj] at hmax hz
    norm_num at hmax hz
    have hor : 8388608 |||
        (unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat =
        8388608 +
          (unpackMantissa (spec := Format.binary32) f.toBits.toBitVec).toNat := by
      simpa using (Nat.two_pow_add_eq_or_of_lt (i := 23) hmv 1).symm
    norm_num [BitVec.toNat_append, Nat.shiftLeft_eq, Format.exponentBias, hor]
    omega

/-- **The exponent of a value in the normal binary32 range.** Let $m$ be a positive natural number
and $e$ an integer with $2^{-126} \le m \cdot 2^e \le (2^{24} - 1) \cdot 2^{104}$. Then
$-149 \le \lfloor \log_2 m \rfloor + e - 23 \le 104$. -/
public theorem normal_exponent_bounds32 (m : Nat) (hm : 0 < m) (e : Int)
    (hlo : (2 : Rat) ^ (-126 : Int) ≤ m * (2 : Rat) ^ e)
    (hhi : (m : Rat) * 2 ^ e ≤ (2 ^ 24 - 1) * (2 : Rat) ^ (104 : Int)) :
    -149 ≤ (m.log2 : Int) + e - 23 ∧ (m.log2 : Int) + e - 23 ≤ 104 := by
  have hp : (0 : Rat) < m * (2 : Rat) ^ e :=
    mul_pos (by exact_mod_cast hm) (two_zpow_pos e)
  have hlog := log_nat_mul_two_zpow m hm e
  have h₁ := (Int.zpow_le_iff_le_log (by decide : 1 < 2) hp).mp hlo
  have hbound : (2 ^ 24 - 1) * (2 : Rat) ^ (104 : Int) < (2 : Rat) ^ (128 : Int) := by
    calc (2 ^ 24 - 1) * (2 : Rat) ^ (104 : Int) <
        2 ^ (24 : Nat) * (2 : Rat) ^ (104 : Int) :=
          mul_lt_mul_of_pos_right (by norm_num) (two_zpow_pos _)
      _ = (2 : Rat) ^ (128 : Int) := by
        rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
        rfl
  have h₂ := (Int.lt_zpow_iff_log_lt (by decide : 1 < 2) hp).mp (hhi.trans_lt hbound)
  rw [hlog] at h₁ h₂
  omega

private theorem roundWithAccuracy_toRat?_of_shift32 (s : Sign) (m : Nat) (e : Int)
    (em : ExtendedMantissa) (t : Int)
    (hshift : shiftToTargetExponent Format.binary32 m e .exact = (em, t))
    (hrlo : 2 ^ 23 ≤ em.roundedMantissa) (hrhi : em.roundedMantissa ≤ 2 ^ 24)
    (htlo : -149 ≤ t) (hthi : t ≤ 104)
    (hcarry : em.roundedMantissa = 2 ^ 24 → t < 104) :
    (Float32.Model.pack (roundWithAccuracy Format.binary32 s m e .exact)).toRat? =
      some ((s.apply em.roundedMantissa : Rat) * 2 ^ t) := by
  by_cases hc : em.roundedMantissa = 2 ^ 24
  · have ht : t + 1 ≤ 104 := by have := hcarry hc; omega
    have htarget : Format.binary32.targetExponent (totalExponent (2 ^ 24) t) = t + 1 := by
      norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent, totalExponent]
      omega
    have hsecond : shiftToTargetExponent Format.binary32 em.roundedMantissa t .exact =
        (ExtendedMantissa.ofMantissaAndAccuracy (2 ^ 23) .exact, t + 1) := by
      simp only [hc, shiftToTargetExponent, htarget, shiftToExponent]
      have hsub : (t + 1 - t).toNat = 1 := by omega
      rw [hsub]
      rfl
    have hnz : (2 ^ 23 : Nat) ≠ 0 := pow_ne_zero _ (by decide)
    simp only [roundWithAccuracy, hshift, hsecond, ExtendedMantissa.ofMantissaAndAccuracy,
      hnz, dite_false]
    trans some ((s.apply (2 ^ 23) : Rat) * 2 ^ (t + 1))
    · exact toRat?_pack_normal32 s (2 ^ 23) (t + 1) (by decide) (by decide) (by decide)
        (by omega) ht
    rw [hc]
    cases s <;> simp [Sign.apply, zpow_add₀ (by decide : (2 : Rat) ≠ 0)] <;> ring
  · have hrlt : em.roundedMantissa < 2 ^ 24 := by omega
    have hrpos : 0 < em.roundedMantissa := by omega
    have hlog : em.roundedMantissa.log2 = 23 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.log_eq_of_pow_le_of_lt_pow hrlo hrlt
    have htarget : Format.binary32.targetExponent (totalExponent em.roundedMantissa t) = t := by
      norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent, totalExponent, hlog]
      omega
    have hsecond : shiftToTargetExponent Format.binary32 em.roundedMantissa t .exact =
        (ExtendedMantissa.ofMantissaAndAccuracy em.roundedMantissa .exact, t) := by
      simp only [shiftToTargetExponent, htarget, shiftToExponent, sub_self, Int.toNat_zero]
      change (Nat.repeat ExtendedMantissa.shiftRightOne 0 _, t + 0) = _
      simp only [Nat.repeat, add_zero]
    simp only [roundWithAccuracy, hshift, hsecond, ExtendedMantissa.ofMantissaAndAccuracy,
      hrpos.ne', dite_false]
    exact toRat?_pack_normal32 s _ t hrpos hrlo hrlt htlo hthi

/-- **Rounding to binary32 in the normal range.** Let $s$ be a sign, $m \ge 2^{23}$ a natural number
and $e$ an integer with $2^{-126} \le m \cdot 2^e \le (2^{24} - 1) \cdot 2^{104}$. Rounding the
exact finite value with sign $s$, significand $m$ and exponent $e$ to the binary32 format and
packing the result gives a finite encoding of $\mathrm{fl}_{24}(\pm m \cdot 2^e)$: the value
$\pm m \cdot 2^e$ with the sign $s$, rounded to 24 significant bits, to nearest with ties to
even. -/
public theorem roundWithAccuracy_normal32 (s : Sign) (m : Nat) (e : Int)
    (hm : 2 ^ 23 ≤ m)
    (hlo : (2 : Rat) ^ (-126 : Int) ≤ m * (2 : Rat) ^ e)
    (hhi : (m : Rat) * 2 ^ e ≤ (2 ^ 24 - 1) * (2 : Rat) ^ (104 : Int)) :
    (Float32.Model.pack (roundWithAccuracy Format.binary32 s m e .exact)).toRat? =
      some (fl 24 ((s.apply m : Rat) * 2 ^ e)) := by
  have hmpos : 0 < m := by omega
  have hlogge : 23 ≤ m.log2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_log_of_pow_le (by decide) hm
  let n := m.log2 - 23
  let t : Int := e + n
  let em := ExtendedMantissa.ofMantissaAndAccuracy m .exact >>> n
  let x : Rat := m * (2 : Rat) ^ e
  have hxpos : 0 < x := mul_pos (by exact_mod_cast hmpos) (two_zpow_pos e)
  have htexp : t = (m.log2 : Int) + e - 23 := by dsimp [t, n]; omega
  obtain ⟨htlo, hthi⟩ := normal_exponent_bounds32 m hmpos e hlo hhi
  rw [← htexp] at htlo hthi
  have htarget : Format.binary32.targetExponent (totalExponent m e) = t := by
    norm_num [Format.targetExponent, Format.mantissaBits, Format.minExponent, totalExponent]
    omega
  have hshift : shiftToTargetExponent Format.binary32 m e .exact = (em, t) := by
    simp only [shiftToTargetExponent, htarget, shiftToExponent]
    have hn : (t - e).toNat = n := by dsimp [t]; omega
    rw [hn]
  have hscale : x / 2 ^ t = (m : Rat) / 2 ^ n := by
    dsimp [x, t]
    rw [zpow_add₀ two_ne_zero, zpow_natCast]
    field_simp
  have hulp : ulpExp 24 x = t := by
    rw [ulpExp, abs_of_pos hxpos, log_nat_mul_two_zpow m hmpos e]
    norm_num
    omega
  have hr : (em.roundedMantissa : Int) = rne (x / 2 ^ t) := by
    rw [hscale]
    exact rounded_shift_eq_rne m n
  have hb := scaled_bounds (p := 24) (by decide) hxpos.ne'
  rw [hulp, abs_of_pos (div_pos hxpos (two_zpow_pos t))] at hb
  have hrlo : 2 ^ 23 ≤ em.roundedMantissa := by
    have h : ((2 ^ 23 : Nat) : Int) ≤ em.roundedMantissa := by
      rw [hr]
      apply le_rne_of_le
      exact_mod_cast hb.1
    exact_mod_cast h
  have hrhi : em.roundedMantissa ≤ 2 ^ 24 := by
    have h : (em.roundedMantissa : Int) ≤ ((2 ^ 24 : Nat) : Int) := by
      rw [hr]
      apply rne_le_of_le
      exact_mod_cast hb.2.le
    exact_mod_cast h
  have hcarry : em.roundedMantissa = 2 ^ 24 → t < 104 := by
    intro hc
    by_contra hn
    have ht : t = 104 := by omega
    have hs : x / 2 ^ t ≤ ((2 ^ 24 - 1 : Int) : Rat) := by
      rw [div_le_iff₀ (two_zpow_pos t), ht]
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using hhi
    have hh := rne_le_of_le hs
    rw [← hr, hc] at hh
    norm_num at hh
  rw [roundWithAccuracy_toRat?_of_shift32 s m e em t hshift hrlo hrhi htlo hthi hcarry]
  have hfl : fl 24 x = (em.roundedMantissa : Rat) * 2 ^ t := by
    rw [fl, hulp, ← hr]
    simp
  cases s <;> simp only [Sign.apply, Int.cast_neg, Int.cast_natCast, neg_mul, fl_neg]
  · rw [hfl]
  · rw [hfl]

end Cslib.Algorithms.Lean.FloatingPoint
