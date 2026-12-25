/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Complex.ValueDistribution.WeakGradient

import Mathlib.Tactic.Linarith

/-!
# The tent inequality for weakly subharmonic functions

The inequality `ValueDistribution.tent_inequality_of_contDiff` for smooth functions with
non-negative Laplacian extends to weakly subharmonic functions, at almost every point.
-/

public section

open Set MeasureTheory Real Filter Topology Function

namespace ValueDistribution

attribute [local instance] isAddHaarMeasure_volume_prod

-- A property that holds almost everywhere on `ℝ × ℝ` holds, for almost every `p`, at almost every
-- point of the translate by `p` of a given measurable curve.
theorem ae_ae_add_of_ae {P : ℝ × ℝ → Prop} (hP : ∀ᵐ x, P x) {A : ℝ → ℝ × ℝ} (hA : Measurable A) :
    ∀ᵐ p : ℝ × ℝ, ∀ᵐ β : ℝ, P (p + A β) := by
  set S : Set (ℝ × ℝ) := toMeasurable volume {x | ¬ P x} with hS
  have hSm : MeasurableSet S := measurableSet_toMeasurable _ _
  have hS0 : volume S = 0 := by rw [hS, measure_toMeasurable]; exact hP
  have hS1 : ∀ᵐ x : ℝ × ℝ, x ∉ S := measure_eq_zero_iff_ae_notMem.1 hS0
  have h1 : ∀ᵐ β : ℝ, ∀ᵐ p : ℝ × ℝ, p + A β ∉ S := Eventually.of_forall fun β ↦
    (measurePreserving_add_right volume (A β)).quasiMeasurePreserving.ae hS1
  have hm : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.1 + A z.2 ∉ S} :=
    ((measurable_fst.add (hA.comp measurable_snd)) hSm).compl
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure ℝ))
    (p := fun p β ↦ p + A β ∉ S) hm).2 h1
  filter_upwards [h2] with p hp
  filter_upwards [hp] with β hβ
  by_contra hne
  exact hβ (subset_toMeasurable _ _ hne)

-- **Tent inequality** for weakly subharmonic functions.
theorem ae_tent_inequality {w : ℝ × ℝ → ℝ} (hw : Measurable w) (hbd : BoundedOnStrips w)
    (hsub : IsWeaklySubharmonic w) {h₁ h₂ τ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (hτ : 0 < τ) :
    ∀ᵐ p : ℝ × ℝ, 0 ≤ (∫ β in -τ..τ, tent τ τ β * (w (p.1 - h₁, p.2 + β) / h₁ +
        w (p.1 + h₂, p.2 + β) / h₂ - (1 / h₁ + 1 / h₂) * w (p.1, p.2 + β))) +
      ∫ x in -h₁..h₂, tent h₁ h₂ x *
        ((w (p.1 + x, p.2 - τ) + w (p.1 + x, p.2 + τ) - 2 * w (p.1 + x, p.2)) / τ) := by
  have hloc := hbd.locallyIntegrable hw
  have hae := tendsto_moll_ae hloc
  have a1 := ae_ae_add_of_ae hae (A := fun β ↦ (-h₁, β)) (by fun_prop)
  have a2 := ae_ae_add_of_ae hae (A := fun β ↦ (h₂, β)) (by fun_prop)
  have a3 := ae_ae_add_of_ae hae (A := fun β ↦ (0, β)) (by fun_prop)
  have a4 := ae_ae_add_of_ae hae (A := fun x ↦ (x, -τ)) (by fun_prop)
  have a5 := ae_ae_add_of_ae hae (A := fun x ↦ (x, τ)) (by fun_prop)
  have a6 := ae_ae_add_of_ae hae (A := fun x ↦ (x, 0)) (by fun_prop)
  filter_upwards [a1, a2, a3, a4, a5, a6] with p b1 b2 b3 b4 b5 b6
  have e1 (β : ℝ) : p + (-h₁, β) = (p.1 - h₁, p.2 + β) := by ext <;> simp [sub_eq_add_neg]
  have e2 (β : ℝ) : p + (h₂, β) = (p.1 + h₂, p.2 + β) := by ext <;> simp
  have e3 (β : ℝ) : p + (0, β) = (p.1, p.2 + β) := by ext <;> simp
  have e4 (x : ℝ) : p + (x, -τ) = (p.1 + x, p.2 - τ) := by ext <;> simp [sub_eq_add_neg]
  have e5 (x : ℝ) : p + (x, τ) = (p.1 + x, p.2 + τ) := by ext <;> simp
  have e6 (x : ℝ) : p + (x, 0) = (p.1 + x, p.2) := by ext <;> simp
  simp only [e1] at b1
  simp only [e2] at b2
  simp only [e3] at b3
  simp only [e4] at b4
  simp only [e5] at b5
  simp only [e6] at b6
  obtain ⟨M, hM⟩ := hbd (|p.1| + h₁ + h₂ + 1)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0 (by rw [abs_zero]; positivity))
  have hbound (n : ℕ) (s θ : ℝ) (hs : |s| ≤ |p.1| + h₁ + h₂) : |moll n w (s, θ)| ≤ M := by
    have h1 := abs_le.1 hs
    refine moll_mono_const (s₀ := -(|p.1| + h₁ + h₂)) (s₁ := |p.1| + h₁ + h₂)
      (fun s θ h2 h3 ↦ hM s θ ?_) hloc n h1.1 h1.2 θ
    rw [abs_le]
    constructor <;> linarith
  have cG (n : ℕ) := (contDiff_moll hloc n).continuous
  have hs1 : |p.1 - h₁| ≤ |p.1| + h₁ + h₂ := by
    have := abs_sub p.1 h₁
    rw [abs_of_pos hh₁] at this
    linarith
  have hs2 : |p.1 + h₂| ≤ |p.1| + h₁ + h₂ := by
    have := abs_add_le p.1 h₂
    rw [abs_of_pos hh₂] at this
    linarith
  have hs3 : |p.1| ≤ |p.1| + h₁ + h₂ := by linarith
  have hs4 (x : ℝ) (hx : x ∈ uIoc (-h₁) h₂) : |p.1 + x| ≤ |p.1| + h₁ + h₂ := by
    rw [uIoc_of_le (by linarith)] at hx
    have h1 := abs_add_le p.1 x
    have h2 : |x| ≤ h₁ + h₂ := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2]
    linarith
  have key := fun n : ℕ ↦ tent_inequality_of_contDiff (contDiff_moll hloc n)
    (laplacian_moll_nonneg hloc hsub n) hh₁ hh₂ hτ p.1 p.2
  refine ge_of_tendsto' (x := atTop) (Tendsto.add ?_ ?_) key
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ M / h₁ + M / h₂ + (1 / h₁ + 1 / h₂) * M) (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun β _ ↦ ?_)
      (continuous_const.intervalIntegrable _ _) ?_
    · have := cG n
      have := continuous_tent τ τ
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Real.norm_of_nonneg (tent_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (tent_le_one hτ hτ β)).trans ?_
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · rw [norm_div, Real.norm_of_nonneg hh₁.le]
        exact div_le_div_of_nonneg_right (hbound n _ _ hs1) hh₁.le
      · rw [norm_div, Real.norm_of_nonneg hh₂.le]
        exact div_le_div_of_nonneg_right (hbound n _ _ hs2) hh₂.le
      · rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hbound n _ _ hs3) (by positivity)
    · filter_upwards [b1, b2, b3] with β c1 c2 c3 _
      exact (((c1.div_const _).add (c2.div_const _)).sub (c3.const_mul _)).const_mul _
  · refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (M + M + 2 * M) / τ) (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x hx ↦ ?_)
      (continuous_const.intervalIntegrable _ _) ?_
    · have := cG n
      have := continuous_tent h₁ h₂
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · rw [norm_mul, Real.norm_of_nonneg (tent_nonneg _ _ _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (tent_le_one hh₁ hh₂ x)).trans ?_
      rw [norm_div, Real.norm_of_nonneg hτ.le]
      refine div_le_div_of_nonneg_right ?_ hτ.le
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
      · exact hbound n _ _ (hs4 x hx)
      · exact hbound n _ _ (hs4 x hx)
      · rw [norm_mul, Real.norm_of_nonneg zero_le_two]
        exact mul_le_mul_of_nonneg_left (hbound n _ _ (hs4 x hx)) zero_le_two
    · filter_upwards [b4, b5, b6] with x c1 c2 c3 _
      exact (((c1.add c2).sub (c3.const_mul _)).div_const _).const_mul _

end ValueDistribution
