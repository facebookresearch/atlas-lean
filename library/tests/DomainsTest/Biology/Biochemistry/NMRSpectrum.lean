/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biochemistry.NMRSpectrum
import Mathlib.Tactic.NormNum

/-! One measured shift and a single resonance. -/

open MeasureTheory ProbabilityTheory Domains.Biology.Biochemistry.NMRSpectrum
open scoped NNReal

private def singlet : Multiplet := ⟨2, 3, [(1, 0)]⟩

private noncomputable def T : Matrix (Fin 1) (Fin 1) ℝ :=
  design (fun _ => [singlet]) 1 (fun _ => 3)

/-- Two protons contribute twice the unit-width Lorentzian at its center. -/
example : T 0 0 = 2 * Real.pi⁻¹ := by
  norm_num [T, design, template, singlet, Multiplet.profile, cauchyPDFReal]

/-- Negating the coordinate also negates the fitted mean but preserves the white noise. -/
example (β θ : Fin 1 → ℝ) :
    (spectrumLaw T (-LinearMap.id) β θ 1).map (fun x => -x) =
      regressionLaw T (-LinearMap.id) β θ 1 :=
  map_spectrumLaw T (LinearIsometryEquiv.neg ℝ) β θ 1

/-- A nonempty catalogue leaves the likelihood nonidentifiable even for identity analysis. -/
example : ¬ Set.InjOn (fun z : (Fin 1 → ℝ) × (Fin 1 → ℝ) =>
    regressionLaw T LinearMap.id z.1 z.2 1) {z | 0 ≤ z.1} :=
  regressionLaw_not_injective _ _ _ one_pos

/-- The joint density can distinguish equal-likelihood pairs for this spectrum. -/
example (H : Hyperparameters 1) : ∃ β θ : Fin 1 → ℝ, 0 ≤ β ∧ β ≠ 0 ∧
    regressionLaw T LinearMap.id 0 0 1 = regressionLaw T LinearMap.id β θ 1 ∧
    0 < priorKernel H LinearMap.id ((1, 1), 0, fun _ => H.h - 1) ∧
    priorKernel H LinearMap.id ((1, 1), θ, fun _ => H.h - 1) = 0 := by
  apply prior_distinguishes H T (ContinuousLinearEquiv.refl ℝ _) 0 0
  norm_num [T, design, template, singlet, Multiplet.profile, cauchyPDFReal]
  positivity
