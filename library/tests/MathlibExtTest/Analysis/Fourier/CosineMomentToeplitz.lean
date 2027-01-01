/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CosineMomentToeplitz
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

namespace CosineMomentToeplitzTest
open Real Real.CosineMoments MeasureTheory Set Matrix Finset

-- Two unit atoms, one at each endpoint: total mass two, even moments two, odd moments zero.
example (d : ℕ) : Matrix.PosSemidef (n := Fin (d + 1))
    (fun i j ↦ 1 + (-1 : ℝ) ^ ((i.val - j.val) + (j.val - i.val))) := by
  let μ : FiniteMeasure ℝ := ⟨Measure.dirac 0 + Measure.dirac π, inferInstance⟩
  apply (toeplitz_posSemidef_iff_cosine_moments (fun k ↦ 1 + (-1 : ℝ) ^ k)).mpr ?_ d
  refine ⟨μ, ?_, fun k ↦ ?_⟩
  · change ((Measure.dirac 0 + Measure.dirac π : Measure ℝ) (Icc (0 : ℝ) π)ᶜ).toNNReal = 0
    simp [Measure.dirac_apply' _ measurableSet_Icc.compl, pi_pos.le]
  · change (∫ θ, cos ((k : ℝ) * θ) ∂(Measure.dirac 0 + Measure.dirac π)) = _
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [cos_nat_mul_pi]

-- The first two moments 1,1 are compatible, but prescribing the second-order moment −1
-- is impossible: the 3-by-3 section has a negative quadratic form at (1,−1,1).
example : ¬∃ μ : FiniteMeasure ℝ, μ (Icc (0 : ℝ) π)ᶜ = 0 ∧
    ∀ k : ℕ, (∫ θ, cos ((k : ℝ) * θ) ∂(μ : Measure ℝ)) = (if k = 2 then -1 else 1) := by
  intro represented
  have psd := (toeplitz_posSemidef_iff_cosine_moments (fun k ↦ if k = 2 then -1 else 1)).mpr
    represented 2
  have bad := psd.dotProduct_mulVec_nonneg (![1, -1, 1] : Fin 3 → ℝ)
  norm_num [dotProduct, mulVec, Fin.sum_univ_succ, Fin.reduceFinMk] at bad

-- The zero measure represents the zero sequence; y₀ need not be strictly positive.
example : ∃ μ : FiniteMeasure ℝ, μ (Icc (0 : ℝ) π)ᶜ = 0 ∧
    ∀ k : ℕ, (∫ θ, cos ((k : ℝ) * θ) ∂(μ : Measure ℝ)) = 0 := by
  apply (toeplitz_posSemidef_iff_cosine_moments (fun _ ↦ 0)).mp
  intro d; exact Matrix.PosSemidef.zero

end CosineMomentToeplitzTest
