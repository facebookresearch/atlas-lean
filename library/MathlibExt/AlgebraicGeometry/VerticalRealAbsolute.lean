/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ModelIntegerDVR
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Real absolute values from vertical orders

Exponentiate the order of vanishing at a DVR stalk. To check extension
of the base norm it suffices to check the integer units and one parameter,
since the original field is obtained by inverting that parameter.
-/

set_option autoImplicit false
noncomputable section

namespace MathlibExt.AlgebraicGeometry.DivisorialModels

open _root_.AlgebraicGeometry ModelLineMetrics NonarchimedeanChernModels

section

variable {Z : Scheme.{0}} [IsIntegral Z] [IsLocallyNoetherian Z] (y : Z)
  [IsDiscreteValuationRing (Z.presheaf.stalk y)]

private lemma order_absolute (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∃ w : AbsoluteValue Z.functionField ℝ,
      (∀ a b, w (a + b) ≤ max (w a) (w b)) ∧
      ∀ a, a ≠ 0 → w a = r ^ Scheme.ord a y := by
  classical
  let g (a : Z.functionField) := if a = 0 then 0 else r ^ Scheme.ord a y
  have hz : g 0 = 0 := ite_eq_left rfl
  have hp (a) (ha : a ≠ 0) : g a = r ^ Scheme.ord a y := ite_eq_right ha
  have hpos (a) (ha : a ≠ 0) : 0 < g a := (hp a ha).symm ▸ zpow_pos hr _
  have hn (a) : 0 ≤ g a := by
    by_cases ha : a = 0
    · rw [ha, hz]
    · exact (hpos a ha).le
  have hmul (a b) : g (a * b) = g a * g b := by
    by_cases ha : a = 0
    · rw [ha, hz, zero_mul, zero_mul, hz]
    by_cases hb : b = 0
    · rw [hb, hz, mul_zero, mul_zero, hz]
    rw [hp _ (mul_ne_zero ha hb), Scheme.ord_mul ha hb, zpow_add₀ hr.ne', hp a ha, hp b hb]
  have hadd (a b) : g (a + b) ≤ max (g a) (g b) := by
    by_cases ha : a = 0
    · rw [ha, zero_add]
      exact le_max_right _ _
    by_cases hb : b = 0
    · rw [hb, add_zero]
      exact le_max_left _ _
    by_cases hs : a + b = 0
    · rw [hs, hz]
      exact (hn a).trans (le_max_left _ _)
    rw [hp _ hs, hp a ha, hp b hb]
    rcases min_le_iff.mp (Scheme.ord_add (x := y) hs) with h | h
    · exact (zpow_right_anti₀ hr hr1.le h).trans (le_max_left _ _)
    · exact (zpow_right_anti₀ hr hr1.le h).trans (le_max_right _ _)
  have he (a) : g a = 0 ↔ a = 0 :=
    ⟨fun h ↦ by_contra fun ha ↦ (hpos a ha).ne' h, fun h ↦ h.symm ▸ hz⟩
  exact ⟨⟨⟨g, hmul⟩, hn, he, fun a b ↦ (hadd a b).trans (max_le
    (le_add_of_nonneg_right (hn b)) (le_add_of_nonneg_left (hn a)))⟩, hadd, hp⟩

/-- For an integral locally Noetherian scheme, a DVR stalk and a function field
identification with F, transport the ultrametric absolute value of radius
0 < r < 1. The stalk maps to the unit ball, units have norm one and
irreducibles have norm r by `Scheme.ord_algebraMap_irreducible`. -/
public theorem stalk_absolute {F : Type} [Field F] (E : Z.functionField ≃+* F)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    let f := E.toRingHom.comp (algebraMap (Z.presheaf.stalk y) Z.functionField)
    ∃ w : AbsoluteValue F ℝ, (∀ a b, w (a + b) ≤ max (w a) (w b)) ∧
      (∀ a, w (f a) ≤ 1) ∧ (∀ a, IsUnit a → w (f a) = 1) ∧
      ∀ t, Irreducible t → w (f t) = r := by
  intro f
  obtain ⟨w, hu, hw⟩ := order_absolute y r hr hr1
  let W := w.comp (f := E.symm.toRingHom) E.symm.injective
  have he (a) (ha : a ≠ 0) : W (f a) =
      r ^ Scheme.ord (algebraMap (Z.presheaf.stalk y) Z.functionField a) y := by
    change w (E.symm (E _)) = _
    rw [E.symm_apply_apply, hw _ (Scheme.algebraMap_functionField_ne_zero ha)]
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro a b
    change w (E.symm (a + b)) ≤ _
    rw [map_add]
    exact hu _ _
  · intro a
    by_cases ha : a = 0
    · rw [ha, map_zero, map_zero]
      exact zero_le_one
    rw [he a ha]
    simpa only [zpow_zero] using
      zpow_right_anti₀ hr hr1.le (Scheme.ord_algebraMap_nonneg (x := y) ha)
  · intro a ha
    rw [he a ha.ne_zero, Scheme.ord_algebraMap_eq_zero_of_isUnit ha, zpow_zero]
  · intro t ht
    rw [he t ht.ne_zero, Scheme.ord_algebraMap_irreducible ht, zpow_one]

end

/-- For a nonarchimedean field with discrete norm and the given residue datum,
an absolute value along a field map extends the norm if it agrees on integer
units and on the chosen uniformizer, by `IsLocalization.Away.surj` and
`IsDiscreteValuationRing.eq_unit_mul_pow_irreducible`. -/
public theorem extends_discrete_norm {K F : Type} [NormedField K] [Field F]
    (h : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (V : ValuationResidue K h) (v : DiscreteValuation K)
    (σ : K →+* F) (w : AbsoluteValue F ℝ)
    (hu : ∀ a : integerRing K h, IsUnit a → w (σ a.val) = 1)
    (hp : w (σ v.uniformizer) = ‖v.uniformizer‖) :
    ∀ x, w (σ x) = ‖x‖ := by
  have := integer_dvr h V v
  have ht : Prime (baseParameter h v) := by
    rw [← Ideal.span_singleton_prime (baseParameter_ne_zero h v), ← residue_ideal h v V]
    infer_instance
  have hi (a : integerRing K h) : w (σ a.val) = ‖a.val‖ := by
    by_cases ha : a = 0
    · simp [ha]
    obtain ⟨n, u, he⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha ht.irreducible
    have hp' : w (σ (baseParameter h v).val) = ‖(baseParameter h v).val‖ := hp
    rw [he, Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, map_mul, map_pow,
      hu _ u.isUnit, hp', norm_mul, norm_pow, (integer_unit_iff h _).mp u.isUnit]
  intro x
  have := integer_away h v
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (baseParameter h v) x
  change x * v.uniformizer ^ n = a.val at ha
  have he := hi a
  rw [← ha, map_mul, map_pow, map_mul, map_pow, hp, norm_mul, norm_pow] at he
  exact mul_right_cancel₀ (pow_ne_zero _ v.positive.ne') he

end MathlibExt.AlgebraicGeometry.DivisorialModels
