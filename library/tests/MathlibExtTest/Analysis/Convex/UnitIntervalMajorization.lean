/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.UnitIntervalMajorization
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Tactic

/-!
# Tests for majorization of non-decreasing functions on the unit interval

With `∫_x^1 s ds = (1 - x²)/2` and `∫_x^1 c ds = (1 - x) c`, for the classes in `L¹([0, 1])` of
`id` and of constants:

* the class of the constant `1/2` lies in `MPS(id)`;
* the class of `0` lies in `MPS_w(id)` but not in `MPS(id)`, whose integral over `[0, 1]` it
  misses;
* the class of `id` lies in `MPC(id)`, and that of the constant `1/2` does not: `id ≺ 1/2` fails at
  `x = 1/2`, where `∫_{1/2}^1 s ds = 3/8 > 1/4`;
* members of the sets are classes: two members equal almost everywhere on `[0, 1]` are equal, and
  changing a function at the point `2`, outside `[0, 1]`, does not change its class;
* the class of `id` is an extreme point of `MPS(id)`: if it is `a g₁ + b g₂` with `g₁`, `g₂` in
  `MPS(id)`, `a, b > 0` and `a + b = 1`, the integrals of `g₁` and `g₂` over every `[x, 1]` are at
  most those of `id` and average to them, so they equal them, and a class of `L¹([0, 1])` is
  determined by its integrals over the intervals `[x, 1]`.
-/

namespace MathlibExtTest.Analysis.Convex.UnitIntervalMajorization

open MathlibExt.Analysis.Convex.UnitIntervalMajorization Set MeasureTheory

theorem isNondecreasingRightContinuous_id : IsNondecreasingRightContinuous id :=
  ⟨monotone_id.monotoneOn _, fun _ _ => continuous_id.continuousAt.continuousWithinAt⟩

-- The integrals of the class of a function integrable on `[0, 1]` over `[x, 1]` and `[0, 1]`.
theorem setIntegral_toL1 {f : ℝ → ℝ} (hf : Integrable f unitVolume) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ∫ s in Icc x 1, toL1 f s ∂unitVolume = ∫ s in x..1, f s := by
  rw [integral_congr_ae (ae_restrict_of_ae (toL1_ae_eq hf)),
    Measure.restrict_restrict measurableSet_Icc,
    Icc_inter_Icc, max_eq_left hx.1, min_self, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hx.2]

theorem integral_toL1 {f : ℝ → ℝ} (hf : Integrable f unitVolume) :
    ∫ s, toL1 f s ∂unitVolume = ∫ s in (0 : ℝ)..1, f s := by
  rw [integral_congr_ae (toL1_ae_eq hf), integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

theorem integrable_id : Integrable id unitVolume :=
  (monotone_id.monotoneOn _).integrableOn_isCompact isCompact_Icc

theorem integrable_const' (c : ℝ) : Integrable (fun _ : ℝ => c) unitVolume :=
  (monotone_const.monotoneOn _).integrableOn_isCompact isCompact_Icc

theorem tail_id {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ s in Icc x 1, toL1 id s ∂unitVolume = (1 - x ^ 2) / 2 := by
  rw [setIntegral_toL1 integrable_id hx]
  simp [integral_id]

theorem tail_const (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ s in Icc x 1, toL1 (fun _ => c) s ∂unitVolume = (1 - x) * c := by
  rw [setIntegral_toL1 (integrable_const' c) hx]
  simp

-- The class of the constant `1/2` lies in `MPS(id)`.
example : toL1 (fun _ => (1 / 2 : ℝ)) ∈ meanPreservingSpreads id := by
  refine ⟨isNondecreasingRightContinuous_id, isNondecreasing_toL1 (monotone_id.monotoneOn _),
    isNondecreasing_toL1 (monotone_const.monotoneOn _), fun x hx => ?_, ?_⟩
  · rw [tail_id hx, tail_const _ hx]
    nlinarith [hx.1, hx.2]
  · rw [integral_toL1 integrable_id, integral_toL1 (integrable_const' _)]
    simp [integral_id]

-- The class of `0` lies in `MPS_w(id)`.
example : toL1 (fun _ => (0 : ℝ)) ∈ weakMeanPreservingSpreads id := by
  refine ⟨isNondecreasingRightContinuous_id, ⟨isNondecreasing_toL1 (monotone_id.monotoneOn _),
    isNondecreasing_toL1 (monotone_const.monotoneOn _), fun x hx => ?_⟩, ?_⟩
  · rw [tail_id hx, tail_const _ hx]
    nlinarith [hx.1, hx.2]
  · filter_upwards [toL1_ae_eq (integrable_const' 0)] with s hs
    rw [hs]
    rfl

-- It does not lie in `MPS(id)`: its integral over `[0, 1]` is `0`, not `1/2`.
example : toL1 (fun _ => (0 : ℝ)) ∉ meanPreservingSpreads id := by
  rintro ⟨-, -, -, -, h⟩
  rw [integral_toL1 (integrable_const' _), integral_toL1 integrable_id] at h
  simp [integral_id] at h

-- The class of `id` lies in `MPC(id)`.
example : toL1 id ∈ meanPreservingContractions id := by
  refine ⟨isNondecreasingRightContinuous_id,
    majorizes_refl (isNondecreasing_toL1 (monotone_id.monotoneOn _)), ?_⟩
  filter_upwards [toL1_ae_eq integrable_id, ae_restrict_mem measurableSet_Icc] with s hs hs'
  rw [hs]
  exact hs'

-- The class of the constant `1/2` does not lie in `MPC(id)`: `id ≺ 1/2` fails at `x = 1/2`.
example : toL1 (fun _ => (1 / 2 : ℝ)) ∉ meanPreservingContractions id := by
  rintro ⟨-, ⟨-, -, h, -⟩, -⟩
  have h' := h (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [tail_id ⟨by norm_num, by norm_num⟩, tail_const _ ⟨by norm_num, by norm_num⟩] at h'
  norm_num at h'

-- Two members of `MPS(id)` equal almost everywhere on `[0, 1]` are equal.
example {g h : L1UnitInterval} (_ : g ∈ meanPreservingSpreads id)
    (_ : h ∈ meanPreservingSpreads id) (hgh : (g : ℝ → ℝ) =ᵐ[unitVolume] h) : g = h :=
  Lp.ext hgh

-- Changing a function at the point `2`, outside `[0, 1]`, does not change its class.
example : toL1 (Function.update (fun _ => (1 / 2 : ℝ)) 2 7) = toL1 (fun _ => 1 / 2) := by
  have heq : Function.update (fun _ => (1 / 2 : ℝ)) 2 7 =ᵐ[unitVolume] fun _ => 1 / 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact Function.update_of_ne (by intro h; rw [h] at hs; norm_num at hs) _ _
  have hint : Integrable (Function.update (fun _ => (1 / 2 : ℝ)) 2 7) unitVolume :=
    (integrable_const' _).congr heq.symm
  exact Lp.ext ((toL1_ae_eq hint).trans (heq.trans (toL1_ae_eq (integrable_const' _)).symm))

-- The integrals over `[x, 1]` of a combination and of a difference of classes.
theorem setIntegral_add_smul (g₁ g₂ : L1UnitInterval) (a b x : ℝ) :
    ∫ s in Icc x 1, (a • g₁ + b • g₂) s ∂unitVolume =
      a * ∫ s in Icc x 1, g₁ s ∂unitVolume + b * ∫ s in Icc x 1, g₂ s ∂unitVolume := by
  have h : ⇑(a • g₁ + b • g₂) =ᵐ[unitVolume] fun s => a * g₁ s + b * g₂ s := by
    filter_upwards [Lp.coeFn_add (a • g₁) (b • g₂), Lp.coeFn_smul a g₁, Lp.coeFn_smul b g₂]
      with s h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [integral_congr_ae (ae_restrict_of_ae h), integral_add, integral_const_mul,
    integral_const_mul]
  · exact ((L1.integrable_coeFn g₁).const_mul a).restrict
  · exact ((L1.integrable_coeFn g₂).const_mul b).restrict

theorem setIntegral_sub (g₁ g₂ : L1UnitInterval) (x : ℝ) :
    ∫ s in Icc x 1, (g₁ - g₂) s ∂unitVolume =
      ∫ s in Icc x 1, g₁ s ∂unitVolume - ∫ s in Icc x 1, g₂ s ∂unitVolume := by
  rw [integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_sub g₁ g₂)), Pi.sub_def, integral_sub
    (L1.integrable_coeFn g₁).restrict (L1.integrable_coeFn g₂).restrict]

-- A class of `L¹([0, 1])` whose integrals over the intervals `[x, 1]` vanish is zero: these
-- integrals determine those over the intervals `[x, ∞)`, which generate the Borel sets.
theorem eq_zero_of_setIntegral_Icc_eq_zero (u : L1UnitInterval)
    (hu : ∀ x ∈ Icc (0 : ℝ) 1, ∫ s in Icc x 1, u s ∂unitVolume = 0) : u = 0 := by
  have hint : Integrable (u : ℝ → ℝ) unitVolume := L1.integrable_coeFn u
  have huniv : ∫ s, u s ∂unitVolume = 0 := by
    have h0 := hu 0 ⟨le_rfl, zero_le_one⟩
    rwa [Measure.restrict_restrict measurableSet_Icc, inter_self] at h0
  have hIci : ∀ x : ℝ, ∫ s in Ici x, u s ∂unitVolume = 0 := by
    intro x
    rw [Measure.restrict_restrict measurableSet_Ici]
    by_cases hx1 : x ≤ 1
    · have h := hu (max x 0) ⟨le_max_right _ _, max_le hx1 zero_le_one⟩
      rw [Measure.restrict_restrict measurableSet_Icc] at h
      convert h using 3
      ext s
      simp only [mem_inter_iff, mem_Ici, mem_Icc, max_le_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨⟨h1, h2⟩, h3⟩, h2, h3⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, -⟩
        exact ⟨h1, h2, h3⟩
    · have hempty : Ici x ∩ Icc (0 : ℝ) 1 = ∅ := by
        ext s
        simp only [mem_inter_iff, mem_Ici, mem_Icc, mem_empty_iff_false, iff_false, not_and]
        intro h1 _ h3
        linarith
      rw [hempty, Measure.restrict_empty, integral_zero_measure]
  have hall : ∀ t, MeasurableSet t → ∫ s in t, u s ∂unitVolume = 0 := by
    intro t ht
    refine MeasurableSpace.induction_on_inter (C := fun t _ => ∫ s in t, u s ∂unitVolume = 0)
      (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)) isPiSystem_Ici ?_ ?_ ?_ ?_
      t ht
    · simp
    · rintro _ ⟨x, rfl⟩
      exact hIci x
    · intro t htm iht
      rw [setIntegral_compl htm hint, huniv, iht, sub_zero]
    · intro f hfd hfm ihf
      rw [integral_iUnion hfm hfd hint.integrableOn]
      simp [ihf]
  exact Lp.eq_zero_iff_ae_eq_zero.2
    (ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun _ _ _ => hint.integrableOn)
      fun t ht _ => hall t ht)

-- The class of `id` is an extreme point of `MPS(id)`.
example : toL1 id ∈ extremePoints ℝ (meanPreservingSpreads id) := by
  have hmem : toL1 id ∈ meanPreservingSpreads id :=
    ⟨isNondecreasingRightContinuous_id,
      majorizes_refl (isNondecreasing_toL1 (monotone_id.monotoneOn _))⟩
  have key : ∀ g : L1UnitInterval, (∀ x ∈ Icc (0 : ℝ) 1, ∫ s in Icc x 1, g s ∂unitVolume =
      ∫ s in Icc x 1, toL1 id s ∂unitVolume) → g = toL1 id := fun g hg =>
    sub_eq_zero.1 (eq_zero_of_setIntegral_Icc_eq_zero _ fun x hx => by
      rw [setIntegral_sub, hg x hx, sub_self])
  rw [mem_extremePoints]
  refine ⟨hmem, fun g₁ hg₁ g₂ hg₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  have hlin : ∀ x, ∫ s in Icc x 1, toL1 id s ∂unitVolume =
      a * ∫ s in Icc x 1, g₁ s ∂unitVolume + b * ∫ s in Icc x 1, g₂ s ∂unitVolume := by
    intro x
    rw [← hcomb, setIntegral_add_smul]
  have heq : ∀ x ∈ Icc (0 : ℝ) 1,
      ∫ s in Icc x 1, g₁ s ∂unitVolume = ∫ s in Icc x 1, toL1 id s ∂unitVolume ∧
      ∫ s in Icc x 1, g₂ s ∂unitVolume = ∫ s in Icc x 1, toL1 id s ∂unitVolume := by
    intro x hx
    have h1 := hg₁.2.2.2.1 x hx
    have h2 := hg₂.2.2.2.1 x hx
    have e : a * (∫ s in Icc x 1, toL1 id s ∂unitVolume - ∫ s in Icc x 1, g₁ s ∂unitVolume) +
        b * (∫ s in Icc x 1, toL1 id s ∂unitVolume - ∫ s in Icc x 1, g₂ s ∂unitVolume) = 0 := by
      linear_combination (∫ s in Icc x 1, toL1 id s ∂unitVolume) * hab + hlin x
    have p1 := mul_nonneg ha.le (sub_nonneg.2 h1)
    have p2 := mul_nonneg hb.le (sub_nonneg.2 h2)
    have q1 : a * (∫ s in Icc x 1, toL1 id s ∂unitVolume - ∫ s in Icc x 1, g₁ s ∂unitVolume) =
        0 := by linarith
    have q2 : b * (∫ s in Icc x 1, toL1 id s ∂unitVolume - ∫ s in Icc x 1, g₂ s ∂unitVolume) =
        0 := by linarith
    rcases mul_eq_zero.1 q1 with h | h
    · exact absurd h ha.ne'
    rcases mul_eq_zero.1 q2 with h' | h'
    · exact absurd h' hb.ne'
    exact ⟨by linarith, by linarith⟩
  exact ⟨key g₁ fun x hx => (heq x hx).1, key g₂ fun x hx => (heq x hx).2⟩

end MathlibExtTest.Analysis.Convex.UnitIntervalMajorization
