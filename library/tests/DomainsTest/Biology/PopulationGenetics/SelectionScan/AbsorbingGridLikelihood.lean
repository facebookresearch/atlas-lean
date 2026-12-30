/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.SelectionScan.AbsorbingGridLikelihood
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! One interior state with rates two to the right and one to the left. -/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal unitInterval
open Domains.Biology.PopulationGenetics.SelectionScan.AbsorbingGridLikelihood

namespace DomainsTest.Biology.PopulationGenetics.SelectionScan.AbsorbingGridLikelihood

noncomputable section

private def z : Fin 3 → I := ![0, ⟨1 / 2, by constructor <;> norm_num⟩, 1]
private def β : Fin 3 → ℝ≥0 := fun _ ↦ 2
private def δ : Fin 3 → ℝ≥0 := fun _ ↦ 1

example : rateMatrix β δ = !![0, 0, 0; 1, -3, 2; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rateMatrix_apply, β, δ, Fin.ext_iff]

example : (countKernel z ![2, 3] ![0, 2]).real {![0, 3]} = 1 := by
  rw [countKernel_real_singleton, Fin.prod_univ_two]
  norm_num [z]

example : (countKernel z ![2, 3] ![0, 2]).real {![1, 3]} = 0 := by
  rw [countKernel_real_singleton, Fin.prod_univ_two]
  norm_num [z]

/-- For one draw at elapsed time one, the success probability averages the three grid
frequencies against the middle row of the transition matrix. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (J : Ω → Fin 1 → Fin 3) (Y : Ω → Fin 1 → ℕ)
    (hJ : μ.map J = (ctmcInputMeasure (isRateMatrix_rateMatrix β δ)).map
      fun ω (_ : Fin 1) ↦ ctmcPath (rateMatrix β δ) 1 ω 1)
    (hc : IsRegularConditionalDistribution (countKernel z ![1]) Y J μ) :
    μ.real (Y ⁻¹' {![1]}) = ∑ j, (z j : ℝ) * ctmcTransition (rateMatrix β δ) 1 1 j := by
  let v : Fin 2 → Fin 3 → ℝ :=
    ![fun j ↦ if j = 1 then 1 else 0, fun j ↦ (z j : ℝ) * ctmcTransition (rateMatrix β δ) 1 1 j]
  refine likelihood_eq_sum_forward z ![1] ![1] β δ (by decide) ?_ rfl rfl 1
    (by decide) 1 (by norm_num [z]) (by decide) ![1] ?_ (by decide) (by decide) ?_ hc v
    (fun _ ↦ rfl) ?_
  · intro i j h
    change (z i : ℝ) < (z j : ℝ)
    fin_cases i <;> fin_cases j <;> norm_num [z] at *
  · intro k
    fin_cases k
    simp
  · simpa using hJ
  · intro k j
    fin_cases k
    simp [v, ite_mul]

end

end DomainsTest.Biology.PopulationGenetics.SelectionScan.AbsorbingGridLikelihood
