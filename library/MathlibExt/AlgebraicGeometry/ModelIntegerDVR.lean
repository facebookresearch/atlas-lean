/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.NonarchimedeanChernModels
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

import Mathlib.Tactic

/-!
# The discrete ring of model integers

Work in the norm-at-most-one subring itself. Discreteness makes a nonzero
integer associated to a power of the specified uniformizer. The strict
unit ball is its principal ideal and inverting it recovers the original field.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.DivisorialModels

open ModelLineMetrics NonarchimedeanChernModels

variable {K : Type} [NormedField K] (h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
  (v : DiscreteValuation K)

/-- The chosen discrete uniformizer in the nonarchimedean ring of integers. -/
@[expose] public def baseParameter : integerRing K h := ⟨v.uniformizer, v.small.le⟩

/-- The positive norm of the chosen uniformizer rules out zero in the integer ring. -/
public lemma baseParameter_ne_zero : baseParameter h v ≠ 0 := by
  intro he
  exact (norm_pos_iff.mp v.positive) (congrArg Subtype.val he)

/-- An element of the nonarchimedean integer ring is a unit precisely at norm one. -/
public lemma integer_unit_iff (a : integerRing K h) : IsUnit a ↔ ‖a.val‖ = 1 := by
  rw [isUnit_iff_exists_inv]
  constructor
  · rintro ⟨b, hb⟩
    have he : a.val * b.val = 1 := congrArg Subtype.val hb
    exact le_antisymm a.property (calc
      1 = ‖a.val‖ * ‖b.val‖ := by rw [← norm_mul, he, norm_one]
      _ ≤ ‖a.val‖ := mul_le_of_le_one_right (norm_nonneg _) b.property)
  · intro ha
    have hn := norm_pos_iff.mp (show 0 < ‖a.val‖ by rw [ha]; norm_num)
    refine ⟨⟨a.val⁻¹, ?_⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩
    rw [mem_integerRing, norm_inv, ha, inv_one]

private lemma integer_exponent (a : integerRing K h) (ha : a ≠ 0) :
    ∃ n : ℕ, ‖a.val‖ = ‖v.uniformizer‖ ^ n := by
  obtain ⟨n, hn⟩ := v.discrete a.val (fun he ↦ ha (Subtype.ext he))
  have hp : 0 ≤ n := by
    apply (zpow_right_strictAnti₀ v.positive v.small).le_iff_ge.mp
    simpa only [zpow_zero, ← hn] using (show ‖a.val‖ ≤ 1 from a.property)
  exact ⟨n.toNat, by rw [hn, ← zpow_natCast, Int.toNat_of_nonneg hp]⟩

private lemma integer_dvd (a b : integerRing K h) (ha : a ≠ 0) (hb : ‖b.val‖ ≤ ‖a.val‖) :
    a ∣ b := by
  have hn : a.val ≠ 0 := fun he ↦ ha (Subtype.ext he)
  refine ⟨⟨b.val / a.val, ?_⟩, Subtype.ext (mul_div_cancel₀ b.val hn).symm⟩
  rw [mem_integerRing, norm_div]
  exact (div_le_one (norm_pos_iff.mpr hn)).mpr hb

/-- For the supplied valuation residue datum, discreteness identifies its ideal
with the principal ideal of the specified uniformizer. -/
public theorem residue_ideal (V : ValuationResidue K h) :
    V.ideal = Ideal.span {baseParameter h v} := by
  apply le_antisymm
  · intro a ha
    by_cases h0 : a = 0
    · exact h0.symm ▸ Ideal.zero_mem _
    obtain ⟨n, hn⟩ := integer_exponent h v a h0
    have hn0 : n ≠ 0 := by
      intro he
      rw [he, pow_zero] at hn
      exact ((V.normalized _).mp ha).ne hn
    apply Ideal.mem_span_singleton.mpr
    apply integer_dvd h _ _ (baseParameter_ne_zero h v)
    rw [hn]
    change ‖v.uniformizer‖ ^ n ≤ ‖v.uniformizer‖
    simpa only [pow_one] using pow_le_pow_of_le_one v.positive.le v.small.le
      (Nat.one_le_iff_ne_zero.mpr hn0)
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ((V.normalized _).mpr v.small))

/-- The original integer ring is a DVR for the given discrete norm and residue datum,
by `IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization`. -/
public theorem integer_dvr (V : ValuationResidue K h) (v : DiscreteValuation K) :
    IsDiscreteValuationRing (integerRing K h) := by
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  have hp : Prime (baseParameter h v) := by
    rw [← Ideal.span_singleton_prime (baseParameter_ne_zero h v), ← residue_ideal h v V]
    infer_instance
  refine ⟨baseParameter h v, hp.irreducible, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := integer_exponent h v a ha
  have he : ‖((baseParameter h v ^ n).val)‖ = ‖a.val‖ := by
    rw [Subring.coe_pow, norm_pow, hn]
    rfl
  exact ⟨n, associated_of_dvd_dvd (integer_dvd h _ _ (pow_ne_zero n hp.ne_zero) he.ge)
    (integer_dvd h _ _ ha he.le)⟩

/-- Inverting the given parameter in the norm-at-most-one ring gives K with its
original subtype map, by `IsLocalization.Away.mk`. -/
public theorem integer_away : IsLocalization.Away (baseParameter h v) K := by
  refine IsLocalization.Away.mk _ (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp v.positive)) ?_ ?_
  · intro x
    by_cases hx : x = 0
    · exact ⟨0, 0, by simp [hx]⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hx)) v.small
    refine ⟨n, ⟨x * v.uniformizer ^ n, ?_⟩, rfl⟩
    rw [mem_integerRing, norm_mul, norm_pow]
    exact (mul_lt_mul_of_pos_left hn (norm_pos_iff.mpr hx)).le.trans
      (by rw [mul_inv_cancel₀ (norm_pos_iff.mpr hx).ne'])
  · intro a b hab
    exact ⟨0, by rw [show a = b from Subtype.ext hab]⟩

end MathlibExt.AlgebraicGeometry.DivisorialModels
