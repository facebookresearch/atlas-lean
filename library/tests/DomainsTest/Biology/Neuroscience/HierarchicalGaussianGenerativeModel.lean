/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.HierarchicalGaussianGenerativeModel
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for a hierarchical Gaussian model

`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.Space` is two-dimensional.
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.prediction` is a smooth affine map.
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.parameters`,
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.observation`,
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.latents`, and
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.prior` specify a depth-two hierarchy.
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.covariance` has variances 2, 3, and 5;
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.covariance_pos` verifies positivity.

`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.predictions` checks all three predictions.
`DomainsTest.Biology.HierarchicalGaussianGenerativeModel.states` checks all three states.
The examples check every precision and a negative log density
with nonzero residuals and all normalizers retained.
-/

namespace DomainsTest.Biology.HierarchicalGaussianGenerativeModel

open Matrix
open WantedExt.Biology.HierarchicalGaussianGenerativeModelWanted
open scoped ContDiff

noncomputable section

private abbrev Space := EuclideanSpace ℝ (Fin 2)

private def prediction (_l : Fin 2) (t : ℝ) (v : Space) : Space :=
  t • v + WithLp.toLp 2 ![1, -1]

private def parameters : Fin 2 → ℝ := ![2, 3]

private def covariance (l : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  (![2, 3, 5] l : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def observation : Space := WithLp.toLp 2 ![5, -2]

private def latents : Fin 2 → Space :=
  ![WithLp.toLp 2 ![2, 3], WithLp.toLp 2 ![-1, 4]]

private def prior : Space := WithLp.toLp 2 ![1, 2]

private theorem covariance_pos (l : Fin 3) : (covariance l).PosDef := by
  unfold covariance
  apply Matrix.PosDef.one.smul
  fin_cases l <;> norm_num

private theorem states : hierarchyState (L := 2) (fun _ => 2) observation latents 0 = observation ∧
    hierarchyState (L := 2) (fun _ => 2) observation latents 1 = latents 0 ∧
    hierarchyState (L := 2) (fun _ => 2) observation latents 2 = latents 1 := by
  exact ⟨rfl, rfl, rfl⟩

private theorem predictions :
    layerPrediction (fun _ => 2) (fun _ : Fin 2 => ℝ) prediction parameters prior latents 0 =
      WithLp.toLp 2 ![5, 5] ∧
    layerPrediction (fun _ => 2) (fun _ : Fin 2 => ℝ) prediction parameters prior latents 1 =
      WithLp.toLp 2 ![-2, 11] ∧
    layerPrediction (fun _ => 2) (fun _ : Fin 2 => ℝ) prediction parameters prior latents 2 =
      WithLp.toLp 2 ![1, 2] := by
  change prediction 0 (parameters 0) (latents 0) = _ ∧
    prediction 1 (parameters 1) (latents 1) = _ ∧ prior = _
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    norm_num [prediction, parameters, latents, prior, WithLp.ofLp_smul, WithLp.ofLp_add]

example : ∀ l : Fin 3, ((covariance l)⁻¹).PosDef := by
  exact (neg_log_jointDensity_eq (L := 2) (by norm_num) (fun _ => 2) (by decide)
    (fun _ => ℝ) prediction
    (fun l t => ((contDiff_id.const_smul t).add contDiff_const)) parameters
    covariance covariance_pos prior).1

example : -Real.log (jointDensity (fun _ => 2) (fun _ : Fin 2 => ℝ) prediction parameters
      covariance prior observation latents) =
    (1583 / 60 : ℝ) + Real.log (4 * Real.pi) + Real.log (6 * Real.pi) +
      Real.log (10 * Real.pi) := by
  let _ : Invertible (5 : ℝ) := invertibleOfNonzero (by norm_num)
  have h := (neg_log_jointDensity_eq (L := 2) (by norm_num) (fun _ => 2) (by decide)
    (fun _ => ℝ) prediction
    (fun l t => ((contDiff_id.const_smul t).add contDiff_const)) parameters
    covariance covariance_pos prior).2 observation latents
  rw [h]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  rw [predictions.1, predictions.2.1, predictions.2.2, states.1, states.2.1, states.2.2]
  norm_num [observation, latents, covariance, Matrix.inv_smul, smul_smul,
    Matrix.det_smul, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
    WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, Real.log_pow]
  ring

end

end DomainsTest.Biology.HierarchicalGaussianGenerativeModel
