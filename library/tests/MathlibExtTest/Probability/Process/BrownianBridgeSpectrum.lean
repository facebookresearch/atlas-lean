/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianBridgeSpectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! # Midpoint variance and a two-point spectral fluctuation -/

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BrownianBridgeSpectrum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℕ → Ω → ℝ}

-- Both pinned endpoints vanish term by term, before taking any limit in law.
example (N : ℕ) (ω : Ω) :
    brownianBridgeSineSum Z N 0 ω = 0 ∧ brownianBridgeSineSum Z N 1 ω = 0 := by
  constructor
  · simp [brownianBridgeSineSum]
  · apply Finset.sum_eq_zero; intro k _
    have h := Real.sin_nat_mul_pi (k + 1)
    simp only [Nat.cast_add_one] at h
    simp [h]

-- Removing just the first sine mode subtracts 2/π² from the midpoint variance 1/4.
example (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (hi : iIndepFun Z P) :
    ∃ M : Ω → ℝ, HasLaw (fun ω ↦ M ω - √2 / π * Z 0 ω)
      (gaussianReal 0 (1 / 4 - 2 / π ^ 2 : ℝ).toNNReal) P := by
  obtain ⟨X, _, h, _⟩ := brownianBridge_sine_fluctuations hZ hi
  let m : Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨X m, ?_⟩
  have hm := h 1 (fun _ ↦ m) (fun _ ↦ 1) 1
  have hsin : sin (π * (1 / 2)) = 1 := by rw [mul_one_div]; exact sin_pi_div_two
  norm_num [m, brownianBridgeSineSum, Fin.sum_univ_one] at hm ⊢
  simpa only [hsin, mul_one] using hm

-- Errors at 1/4 and 3/4 have independent limiting coordinates; their difference is not zero.
example (hZ : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P) (hi : iIndepFun Z P) :
    have : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
    ∃ U V : Ω → ℝ, TendstoInDistribution (fun (N : ℕ) ω ↦ √(N : ℝ) *
      ((U ω - brownianBridgeSineSum Z N (1 / 4) ω) -
       (V ω - brownianBridgeSineSum Z N (3 / 4) ω))) atTop
      (fun ω ↦ (Z 0 ω - Z 1 ω) / π) (fun _ ↦ P) P := by
  intro _
  obtain ⟨X, _, _, h⟩ := brownianBridge_sine_fluctuations hZ hi
  let s : Icc (0 : ℝ) 1 := ⟨1 / 4, by constructor <;> norm_num⟩
  let t : Icc (0 : ℝ) 1 := ⟨3 / 4, by constructor <;> norm_num⟩
  let u : Fin 2 → Icc (0 : ℝ) 1 := ![s, t]
  have hu : Function.Injective u := by
    intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [u, s, t, Subtype.ext_iff] at *
  have hc : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 - v 1) := by fun_prop
  have hl := (h 2 u hu).continuous_comp hc
  refine ⟨X s, X t, hl.congr (fun N ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)⟩
  · change _ - _ = _; simp [u, s, t, mul_sub]
  · change _ - _ = _; norm_num [u, s, t]; ring

variable {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {B : ℝ≥0 → Ω' → ℝ}

-- A repeated time is allowed for the unscaled limit: both coordinates are the same bridge value.
example (hB : IsPreBrownianReal B P') (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 1) P)
    (hi : iIndepFun Z P) :
    have : IsProbabilityMeasure P := (hZ 0).isProbabilityMeasure
    have : IsProbabilityMeasure P' := (hB.hasLaw_eval 1).isProbabilityMeasure
    TendstoInDistribution (fun N ω ↦ (2 : ℝ) * brownianBridgeSineSum Z N (1 / 2) ω) atTop
      (fun ω ↦ 2 * B (1 / 2) ω - B 1 ω) (fun _ ↦ P) P' := by
  intro _ _
  let m : Icc (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩
  have h := hB.sineSum_tendsto_bridge hZ hi (d := 2) (fun _ ↦ m)
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1) := by fun_prop
  apply (h.continuous_comp hc).congr
  · exact fun N ↦ ae_of_all _ fun ω ↦ by change _ + _ = _; simp [m, two_mul]
  · exact ae_of_all _ fun ω ↦ by
      change (_ - _) + (_ - _) = _
      have htime : (1 / 2 : ℝ).toNNReal = 1 / 2 := by
        apply NNReal.eq; rw [Real.coe_toNNReal _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]; norm_num
      dsimp only [m]; rw [htime]; ring

end MathlibExtTest.Probability.BrownianBridgeSpectrum
