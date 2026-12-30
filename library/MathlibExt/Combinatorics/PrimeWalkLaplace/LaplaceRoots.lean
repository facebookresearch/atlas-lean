/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.ZMod
import MathlibExt.Analysis.Normed.Algebra.ExponentialLimit
import Mathlib.Tactic

/-!
# Roots near a unit complex number

For positive `d`, average a geometric series of length `d` over rotations by `d`th roots
of unity. Some rotation gives a series of norm at least one. This gives a nearby root
whenever a power is close to one. A second geometric sum separates distinct roots.
-/

open Finset
open scoped ComplexConjugate

namespace MathlibExt.Combinatorics.PrimeWalk

variable {z u v : ℂ} {d : ℕ}

/-- On the unit circle, `NormedSpace.norm_pow_sub_pow_le` bounds the distance between
the `n`th powers by `n` times the original distance. -/
public lemma unit_pow_bound (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    ‖u ^ n - v ^ n‖ ≤ n * ‖u - v‖ := by
  simpa [hu, hv] using NormedSpace.norm_pow_sub_pow_le u v n

/-- For a positive modulus, the standard character at `a n` is the `n`th power of
its value at `a`, by `AddChar.mulShift_spec'`. -/
public lemma std_power [NeZero d] (a : ZMod d) (n : ℕ) :
    ZMod.stdAddChar (a * (n : ZMod d)) = ZMod.stdAddChar a ^ n := by
  rw [mul_comm]
  exact AddChar.mulShift_spec' ZMod.stdAddChar n a

/-- Values of the standard additive character modulo a positive integer `d` are
`d`th roots of unity, by `AddChar.val_mem_rootsOfUnity`. -/
public lemma std_root [NeZero d] (a : ZMod d) : ZMod.stdAddChar a ^ d = 1 := by
  have hd := NeZero.pos d
  simpa only [mem_rootsOfUnity', IsUnit.unit_spec, Nat.toPNat'_coe, ZMod.ringChar_zmod_n,
    ite_eq_left hd] using ZMod.stdAddChar.val_mem_rootsOfUnity a
      (by rw [ZMod.ringChar_zmod_n]; exact hd)

private lemma rotation (z : ℂ) (d : ℕ) [NeZero d] :
    ∃ a : ZMod d, 1 ≤ ‖∑ k ∈ range d, (z * ZMod.stdAddChar a) ^ k‖ := by
  classical
  have he : (∑ a : ZMod d, ∑ k ∈ range d, (z * ZMod.stdAddChar a) ^ k) = d := by
    rw [sum_comm]
    simp_rw [mul_pow, ← std_power, ← mul_sum,
      AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar d)]
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (NeZero.pos d))]
    · simp [ZMod.card]
    intro k hk hk0
    have hk' : (k : ZMod d) ≠ 0 := fun h =>
      (mem_range.mp hk).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
        ((ZMod.natCast_eq_zero_iff k d).mp h))
    rw [ite_eq_right hk', Nat.cast_zero, mul_zero]
  by_contra! h
  have hl := (norm_sum_le ..).trans_lt (sum_lt_sum_of_nonempty univ_nonempty
    (fun a _ => h a))
  rw [he] at hl
  simp [ZMod.card] at hl

/-- For any complex number `z` and positive `d`, there is a unit complex `d`th root
of unity within distance `‖z^d - 1‖` of `z`. -/
public theorem nearby_root (z : ℂ) (hd : 0 < d) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ d = 1 ∧ ‖z - w‖ ≤ ‖z ^ d - 1‖ := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a, ha⟩ := rotation z d
  let w := ZMod.stdAddChar a
  have hw : ‖w‖ = 1 := AddChar.norm_apply _ _
  have hw' : w ^ d = 1 := std_root a
  refine ⟨conj w, by rw [Complex.norm_conj, hw], by rw [← map_pow, hw', map_one], ?_⟩
  have he : ‖z - conj w‖ = ‖z * w - 1‖ := by
    rw [← mul_one ‖z - conj w‖, ← hw, ← norm_mul, sub_mul, Complex.conj_mul', hw]
    norm_num
  rw [he]
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) ha) ?_
  change ‖∑ k ∈ range d, (z * w) ^ k‖ * ‖z * w - 1‖ ≤ _
  rw [← norm_mul, geom_sum_mul, mul_pow, hw', mul_one]

private lemma root_gap (hd : 0 < d) (hz : ‖z‖ = 1) (he : z ^ d = 1)
    (hl : d * ‖z - 1‖ < 1) : z = 1 := by
  by_contra h
  have hs : ∑ i ∈ range d, z ^ i = 0 := by rw [geom_sum_eq h, he, sub_self, zero_div]
  have ht : ‖∑ i ∈ range d, (z ^ i - 1)‖ < ∑ _i ∈ range d, (1 : ℝ) := by
    refine (norm_sum_le ..).trans_lt (sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hd.ne') ?_)
    intro i hi
    have hi' : (i : ℝ) ≤ d := by exact_mod_cast (mem_range.mp hi).le
    have hi'' := unit_pow_bound hz (norm_one (α := ℂ)) i
    rw [one_pow] at hi''
    exact hi''.trans_lt ((mul_le_mul_of_nonneg_right hi' (norm_nonneg _)).trans_lt hl)
  simp [sum_sub_distrib, hs] at ht

/-- Unit complex roots with positive common exponent `d` agree whenever their distance
times `d` is strictly less than one. -/
public theorem roots_agree (hd : 0 < d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu' : u ^ d = 1) (hv' : v ^ d = 1) (hl : d * ‖u - v‖ < 1) : u = v := by
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
  apply (div_eq_one_iff_eq hn).mp
  apply root_gap hd
  · rw [norm_div, hu, hv, div_one]
  · rw [div_pow, hu', hv', div_one]
  rw [div_sub_one hn, norm_div, hv, div_one]
  exact hl


/-- A complex number of positive order `d` is a standard character value at a unit
modulo `d`, by `Complex.isPrimitiveRoot_iff`. -/
public lemma unit_frequency [NeZero d] (he : orderOf z = d) :
    ∃ a : ZMod d, IsUnit a ∧ ZMod.stdAddChar a = z := by
  have hp : IsPrimitiveRoot z d := he ▸ IsPrimitiveRoot.orderOf z
  obtain ⟨k, _, hc, hk⟩ := (Complex.isPrimitiveRoot_iff z d (NeZero.ne d)).mp hp
  refine ⟨ZMod.unitOfCoprime k hc, Units.isUnit _, ?_⟩
  rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast, ZMod.stdAddChar_coe]
  convert hk using 1
  congr 1
  push_cast
  ring

end MathlibExt.Combinatorics.PrimeWalk
