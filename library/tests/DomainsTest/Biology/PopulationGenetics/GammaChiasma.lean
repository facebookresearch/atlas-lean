/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.GammaChiasma

/-!
# Tests for stationary gamma chiasma calibration
-/

open MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.GammaChiasmaWanted
open scoped NNReal

private noncomputable abbrev P := modelMeasure 2 4

example :
    IsProbabilityMeasure P ∧
    HasLaw (gap false 3) (gammaMeasure 2 4) P ∧
    iIndepFun (fun i : Bool × ℕ => gap i.1 i.2) P ∧
    HasLaw (chiasmaChoice (true, 2)) (uniformOn univ) P ∧
    iIndepFun chiasmaChoice P ∧
    HasLaw (segregation 1) (uniformOn univ) P ∧
    iIndepFun segregation P ∧
    IndepFun (fun ω b => segregation b ω)
      (fun ω => (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1)) P := by
  have h := gamma_chiasma_calibration 2 (by norm_num)
  simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h
  obtain ⟨hP, hGap, hIndGap, _, _, _, hChoice, hIndChoice, hSeg, hIndSeg, hRest, _⟩ := h
  exact ⟨hP, hGap (false, 3), hIndGap, hChoice (true, 2), hIndChoice, hSeg 1, hIndSeg, hRest⟩

example :
    Measurable (windowCount (-1) 2) ∧
    (∀ᵐ ω ∂P, (windowIndices (-1) 2 ω).Finite) ∧
    Integrable (fun ω => (windowCount (-1) 2 ω : ℝ)) P ∧
    (∀ᵐ ω ∂P, chiasmaCount 1 ω ≤ chiasmaCount 2 ω) := by
  have h := gamma_chiasma_calibration 2 (by norm_num)
  simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h
  obtain ⟨_, _, _, hWindow, _, hMono, _⟩ := h
  obtain ⟨hm, hf, hi⟩ := hWindow (-1) 2
  exact ⟨hm, hf, hi, hMono.mono fun _ hω => hω one_le_two⟩

private def starts (i : Fin 2) : ℝ := if i = 0 then -1 else 0

private def lengths (i : Fin 2) : ℝ≥0 := if i = 0 then 2 else 3

example :
    (P.map (fun ω i => windowCount (-2 + starts i) (lengths i) ω) =
      P.map (fun ω i => windowCount (starts i) (lengths i) ω)) ∧
    (P.map (fun ω i => windowCount (2 + starts i) (lengths i) ω) =
      P.map (fun ω i => windowCount (starts i) (lengths i) ω)) := by
  have h := gamma_chiasma_calibration 2 (by norm_num)
  simp only [show (2 : ℝ) * 2 = 4 by norm_num] at h
  obtain ⟨_, _, _, _, hShift, _⟩ := h
  exact ⟨hShift (-2) 2 starts lengths, hShift 2 2 starts lengths⟩

example :
    (∀ᵐ ω ∂modelMeasure 2 3, (obligateIndices 2 ω).Finite ∧ 1 ≤ obligateCount 2 ω) ∧
    obligateMean 1 2 = 3 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hObligate, hMean, _⟩ :=
    gamma_chiasma_calibration 2 (by norm_num)
  exact ⟨hObligate 3 (by norm_num) 2 (by norm_num), hMean⟩

example :
    0 < calibrationLikelihood 3 (1 / 10) ∧
    calibrationLikelihood 3 (1 / 10) < 1 ∧
    calibrationLikelihood 2 (1 / 10) = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hLike⟩ :=
    gamma_chiasma_calibration 1 (by norm_num)
  obtain ⟨hPos, hLe, hEq⟩ := hLike 3 (1 / 10)
  exact ⟨hPos, lt_of_le_of_ne hLe (fun h => (by norm_num : (3 : ℝ) ≠ 2) (hEq.mp h)),
    (hLike 2 (1 / 10)).2.2.mpr rfl⟩
