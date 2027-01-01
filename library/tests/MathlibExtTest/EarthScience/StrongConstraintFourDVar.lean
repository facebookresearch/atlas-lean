/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.EarthScience.StrongConstraintFourDVar

import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for the strong-constraint cost with one observation time

Apply
[MathlibExt.EarthScience.StrongConstraintFourDVarWanted.strongConstraintFourDVarCost_zero_eq_threeDVarCost](https://doi.org/10.1002/qj.49711347812)
to positive-definite covariance matrices in scalar and rectangular observation examples.
The scalar example has background `1`, observation `4`, and states `2` and `6`.
The rectangular example uses a two-dimensional state, background covariance `2I`,
observation covariance `[2]`, observation matrix `[1, 1]`, background `[1, 2]`, and
observation `[4]`. States `[2, 3]` and `[0, 1]` have nonzero background and observation
terms, with observation residuals of opposite signs.

`MathlibExtTest.EarthScience.StrongConstraintFourDVar.backgroundCovariance`,
`MathlibExtTest.EarthScience.StrongConstraintFourDVar.observationCovariance`, and
`MathlibExtTest.EarthScience.StrongConstraintFourDVar.observationMatrix` specify these matrices.
`MathlibExtTest.EarthScience.StrongConstraintFourDVar.rectangularCost` is defined by the
one-time strong-constraint cost equation, including its observation sum.

## Main results

`MathlibExtTest.EarthScience.StrongConstraintFourDVar.scalar_cost_values` and
`MathlibExtTest.EarthScience.StrongConstraintFourDVar.rectangular_cost_values` transport
the strong-constraint costs to the 3D-Var cost before checking values: `5 / 2` and `29 / 2`
in the scalar case, and `3 / 4` and `11 / 4` in the rectangular case.
Both non-identity covariance inverses contribute to the latter values.

Sources: O. Talagrand and P. Courtier (1987), Section 2,
https://doi.org/10.1002/qj.49711347812;
K. Law, A. Stuart, and K. Zygalakis (2015), Sections 2.3.4 and 3.3,
https://doi.org/10.1007/978-3-319-20325-6;
M. Asch, M. Bocquet, and M. Nodet (2016), Chapter 2,
https://doi.org/10.1137/1.9781611974546.
-/

@[expose] public section

open Matrix
open MathlibExt.EarthScience.StrongConstraintFourDVarWanted
open scoped BigOperators NNReal

namespace MathlibExtTest.EarthScience.StrongConstraintFourDVar

/-- `MathlibExtTest.EarthScience.StrongConstraintFourDVar.scalar_cost_values` checks the scalar
one-time strong-constraint cost with unit covariances, background `1`, and observation `4`
at states `2` and `6`. -/
public theorem scalar_cost_values :
    let J : (Fin 1 → ℝ) → ℝ≥0 := fun x =>
      ⟨(1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (4 - x 0) ^ 2), by positivity⟩
    (J ![2] : ℝ) = 5 / 2 ∧ (J ![6] : ℝ) = 29 / 2 := by
  let J : (Fin 1 → ℝ) → ℝ≥0 := fun x =>
    ⟨(1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (4 - x 0) ^ 2), by positivity⟩
  change (J ![2] : ℝ) = 5 / 2 ∧ (J ![6] : ℝ) = 29 / 2
  have h (x₀ : Fin 1 → ℝ) :
      (J x₀ : ℝ) = MathlibExt.LinearAlgebra.ThreeDVar.Cost
        (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 1 ![1] ![4] x₀ := by
    apply strongConstraintFourDVarCost_zero_eq_threeDVarCost
      1 (fun _ => 1) 1 (fun _ => 1) ![1] (fun _ => ![4])
      (fun k => Fin.elim0 k) (fun _ x => (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x)
      Matrix.PosDef.one (fun _ => Matrix.PosDef.one) 1 (fun _ => rfl) J
    intro x
    dsimp only
    rw [Fin.sum_univ_one]
    simp only [inv_one, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one]
    change (1 / 2 : ℝ) * ((x 0 - 1) ^ 2 + (4 - x 0) ^ 2) =
      (1 / 2 : ℝ) * ((x 0 - 1) * (x 0 - 1)) +
        (1 / 2 : ℝ) * ((4 - x 0) * (4 - x 0))
    ring
  constructor
  · rw [h]
    norm_num [MathlibExt.LinearAlgebra.ThreeDVar.Cost, dotProduct]
  · rw [h]
    norm_num [MathlibExt.LinearAlgebra.ThreeDVar.Cost, dotProduct]

private def backgroundCovariance : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1

private def observationCovariance : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1

private def observationMatrix : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]

private noncomputable def rectangularCost (x : Fin 2 → ℝ) : ℝ≥0 :=
  ⟨(1 / 2 : ℝ) * ((x - ![1, 2]) ⬝ᵥ (backgroundCovariance⁻¹ *ᵥ (x - ![1, 2]))) +
    (1 / 2 : ℝ) * ∑ _k : Fin 1,
      (![4] - observationMatrix *ᵥ x) ⬝ᵥ
        (observationCovariance⁻¹ *ᵥ (![4] - observationMatrix *ᵥ x)), by
    have hB : backgroundCovariance.PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hR : observationCovariance.PosDef := Matrix.PosDef.one.smul (by norm_num)
    have hb : 0 ≤ (x - ![1, 2]) ⬝ᵥ (backgroundCovariance⁻¹ *ᵥ (x - ![1, 2])) := by
      simpa only [star_trivial] using hB.inv.posSemidef.dotProduct_mulVec_nonneg (x - ![1, 2])
    have hr : 0 ≤ (![4] - observationMatrix *ᵥ x) ⬝ᵥ
        (observationCovariance⁻¹ *ᵥ (![4] - observationMatrix *ᵥ x)) := by
      simpa only [star_trivial] using
        hR.inv.posSemidef.dotProduct_mulVec_nonneg (![4] - observationMatrix *ᵥ x)
    exact add_nonneg (mul_nonneg (by norm_num) hb)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hr))⟩

private theorem rectangular_cost_values : (rectangularCost ![2, 3] : ℝ) = 3 / 4 ∧
    (rectangularCost ![0, 1] : ℝ) = 11 / 4 := by
  have hB : backgroundCovariance.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hR : observationCovariance.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have h (x₀ : Fin 2 → ℝ) :
      (rectangularCost x₀ : ℝ) = MathlibExt.LinearAlgebra.ThreeDVar.Cost
        backgroundCovariance observationCovariance observationMatrix ![1, 2] ![4] x₀ := by
    apply strongConstraintFourDVarCost_zero_eq_threeDVarCost
      2 (fun _ => 1) backgroundCovariance (fun _ => observationCovariance)
      ![1, 2] (fun _ => ![4]) (fun k => Fin.elim0 k)
      (fun _ x => observationMatrix *ᵥ x) hB (fun _ => hR)
      observationMatrix (fun _ => rfl) rectangularCost
    intro x
    change (1 / 2 : ℝ) * ((x - ![1, 2]) ⬝ᵥ (backgroundCovariance⁻¹ *ᵥ (x - ![1, 2]))) +
      (1 / 2 : ℝ) * ∑ _k : Fin 1,
        (![4] - observationMatrix *ᵥ x) ⬝ᵥ
          (observationCovariance⁻¹ *ᵥ (![4] - observationMatrix *ᵥ x)) = _
    dsimp only
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    rfl
  have hBinv : backgroundCovariance⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    norm_num [backgroundCovariance, Matrix.inv_smul]
  have hRinv : observationCovariance⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    norm_num [observationCovariance, Matrix.inv_smul, Matrix.smul_one_eq_diagonal]
  constructor
  · rw [h]
    norm_num [MathlibExt.LinearAlgebra.ThreeDVar.Cost, hBinv, hRinv,
      observationMatrix, Matrix.mulVec, Matrix.smul_mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two]
  · rw [h]
    norm_num [MathlibExt.LinearAlgebra.ThreeDVar.Cost, hBinv, hRinv,
      observationMatrix, Matrix.mulVec, Matrix.smul_mulVec, dotProduct,
      Fin.sum_univ_one, Fin.sum_univ_two]

end MathlibExtTest.EarthScience.StrongConstraintFourDVar
