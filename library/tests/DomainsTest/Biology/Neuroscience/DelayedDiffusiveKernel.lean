/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.DelayedDiffusiveKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Domains.Biology.Neuroscience.DelayedDiffusiveKernel Complex

namespace DomainsTest.Biology.Neuroscience.DelayedDiffusiveKernel

noncomputable section

private def model : Field where
  h := 2
  offset := 0
  α := 1
  d := 1
  μ := 1
  η := 1
  offset_nonneg := le_rfl
  horizon := by norm_num
  decay_pos := by norm_num

private def left : Site := ⟨-1, by constructor <;> norm_num⟩
private def right : Site := ⟨1, by constructor <;> norm_num⟩

private theorem extremeDelay : (sampleTime model left right : ℝ) = -2 ∧
    (sampleTime model left left : ℝ) = 0 := by norm_num [sampleTime, model, left, right]

private theorem identityLaw : HasFDerivAt (input model id continuous_id)
    (variation ℝ model 1) 0 := input_hasFDerivAt model continuous_id (hasDerivAt_id 0)

private theorem cubicLaw : HasFDerivAt (input model (fun v => v + v ^ 3) (by fun_prop))
    (variation ℝ model 1) 0 := by
  apply input_hasFDerivAt
  convert (hasDerivAt_id (0 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).pow 3) using 1
  · rfl
  · norm_num

private theorem affineWithoutDiffusion (α : ℝ) :
    let p : Field := { model with α := α, d := 0 }
    HasFDerivAt (input p (fun v => 3 + 2 * v) (by fun_prop)) (variation ℝ p 2) 0 := by
  apply input_hasFDerivAt
  simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 3)

private theorem absentComponent (α : ℝ) (x : Site) :
    let p : Field := { model with α := α, d := 0, η := 0 }
    ∀ φ : History p.h ℝ, input p (fun v => 3 + 2 * v) (by fun_prop) φ x = 0 := by
  intro p φ
  rw [input_apply]
  simp [p, Set.IccExtend]

private theorem leftEven : variation ℂ model 1 (modeHistory model 0
    (fun y => cosh (2 * y)) (by fun_prop)) left =
      2 * (cosh 2 - exp (-1) * cosh 1 * (cosh 2 + 2 * sinh 2)) / (1 - 2 ^ 2) := by
  simpa [model, left] using variation_cosh model 1 0 2 left (by norm_num [model])

private theorem rightOdd : variation ℂ model 1 (modeHistory model 0
    (fun y => sinh (2 * y)) (by fun_prop)) right =
      2 * (sinh 2 - exp (-1) * sinh 1 * (2 * cosh 2 + sinh 2)) / (1 - 2 ^ 2) := by
  simpa [model, right] using variation_sinh model 1 0 2 right (by norm_num [model])

private theorem zeroOdd (x : Site) : variation ℂ model 1 (modeHistory model 0
    (fun y => sinh (0 * y)) (by fun_prop)) x = 0 := by
  simpa [model] using variation_sinh model 1 0 0 x (by norm_num [model])

private theorem notNeumann : ¬ (deriv (fun y : ℝ => cosh (2 * y)) (-1) = 0 ∧
    deriv (fun y : ℝ => cosh (2 * y)) 1 = 0) := by
  have hs : sinh (2 : ℂ) ≠ 0 := by
    have hr := (Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hc : (↑(Real.sinh 2) : ℂ) ≠ 0 := by exact_mod_cast hr
    simpa only [Complex.ofReal_sinh, Complex.ofReal_ofNat] using hc
  simpa [hs] using (neumann_profile_iff 1 0 2)

end
end DomainsTest.Biology.Neuroscience.DelayedDiffusiveKernel
