/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.TruncatedGaussianPivot
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! Tests for the geometry of truncation and the null law with no selection. -/

namespace DomainsTest.Biology.CancerGenomics.TruncatedGaussianPivot

open Matrix MeasureTheory ProbabilityTheory Set
open WantedExt.Biology.TruncatedGaussianPivotWanted

-- With no rows, neither endpoint is finite and the pivot is the standard normal tail at the
-- totalized quotient, the ordinary null tail when `tau v σ > 0`.
example {n : ℕ} (Γ : Matrix (Fin 0) (Fin n) ℝ) (v y : Fin n → ℝ) (σ : ℝ) :
    selectivePValue Γ v σ y = 1 - cdf (gaussianReal 0 1) ((v ⬝ᵥ y) / tau v σ) := by
  simp [selectivePValue, lowerBound, upperBound, endpointCDF]

-- At a fixed second coordinate, the inequalities x₁ ≥ x₂ and x₁ ≤ 2x₂ give both
-- finite endpoints. The row x₂ ≥ 0 has zero contrast coefficient and supplies neither.
example : truncationInterval (![![1, -1], ![-1, 2], ![0, 1]] : Matrix (Fin 3) (Fin 2) ℝ)
    ![1, 0] ![3, 2] = Icc 2 4 := by
  have enum (f : Fin 3 → EReal) : (⨅ i, f i) = f 0 ⊓ f 1 ⊓ f 2 := by
    apply le_antisymm (le_inf (le_inf (iInf_le f 0) (iInf_le f 1)) (iInf_le f 2))
    apply le_iInf
    intro i
    fin_cases i <;> simp
  ext t
  norm_num [truncationInterval, lowerBound, upperBound, rho, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, iInf_subtype, iSup_subtype, enum]
  change (↑((3 : ℝ) - 1) : EReal) ≤ ↑t ∧ (t : EReal) ≤ ↑((3 : ℝ) - -1) ↔ _
  norm_num

-- Realize the hypotheses of the full theorem: one standard normal observation, an empty
-- selection matrix, and a constant record. Even rejection at level zero has mass zero.
example : dataLaw (0 : Fin 1 → ℝ) 1
    {y | selectivePValue (0 : Matrix (Fin 0) (Fin 1) ℝ) ![1] 1 y ≤ 0} = 0 := by
  let Γ : Matrix (Fin 0) (Fin 1) ℝ := 0
  have hv : (![1] : Fin 1 → ℝ) ≠ 0 := fun h => by simpa using congrFun h 0
  have hP : IsProbabilityMeasure (dataLaw (0 : Fin 1 → ℝ) 1) := by
    unfold dataLaw
    infer_instance
  have h := selective_gaussian_pivot (fun _ : Fin 1 → ℝ => ()) () (fun _ => Γ)
    (fun _ => ![1]) 0 1 zero_lt_one hv (by simp) (by simp) (by simp)
  simpa [Γ] using (h.2 (by simp)).2 0 le_rfl zero_le_one

end DomainsTest.Biology.CancerGenomics.TruncatedGaussianPivot
