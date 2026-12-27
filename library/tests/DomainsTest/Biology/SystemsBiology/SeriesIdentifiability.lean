/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SeriesIdentifiability
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.Analysis.Calculus.Jacobian

/-! Tests on `x' = 1 + ux`, `x(0) = θ`, `y = x`. The two fields do not commute. -/

open SystemsBiology Set
open scoped ContDiff

namespace SeriesIdentifiabilityTest

private noncomputable def model : InputAffineModel 1 1 1 1 where
  Θ := univ
  isOpen := isOpen_univ
  isConnected := isConnected_univ
  x₀ := id
  f := fun _ _ => 1
  g := fun _ _ => id
  h := fun _ => id
  analytic_x₀ := analyticOnNhd_id
  analytic_f := analyticOnNhd_const
  analytic_g := fun _ => analyticOnNhd_snd
  analytic_h := analyticOnNhd_snd

-- The empty word reads out the initial state. The order of a mixed word matters.
example (θ : Fin 1 → ℝ) : model.generatingCoeff θ [] = θ := rfl

example (θ : Fin 1 → ℝ) : model.generatingCoeff θ [none, some 0] = 1 := by
  simp [InputAffineModel.generatingCoeff, model, fderiv_id]

example (θ : Fin 1 → ℝ) : model.generatingCoeff θ [some 0, none] = 0 := by
  simp [InputAffineModel.generatingCoeff, model, fderiv_id]

-- The single initial-output row has a full-rank Jacobian.
example (θ : Fin 1 → ℝ) :
    (MetaMathlibExt.jacobianMatrix (model.seriesRows (fun _ : Fin 1 => ([], 0))) θ).rank = 1 := by
  have h : model.seriesRows (fun _ : Fin 1 => ([], 0)) = id := by
    funext x i
    rw [Subsingleton.elim i 0]
    rfl
  rw [h, MetaMathlibExt.jacobianMatrix_eq_toMatrix'_fderiv id θ (differentiableAt_id (𝕜 := ℝ)),
    fderiv_id]
  change (LinearMap.toMatrix' (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))).rank = 1
  simp

private noncomputable def zeroInput : {u : ℝ → Fin 1 → ℝ // ContDiff ℝ ∞ u} :=
  ⟨fun _ => 0, contDiff_const⟩

private theorem response (θ : model.Θ) :
    model.IsResponse zeroInput θ 1 (fun t => θ.val + t • (1 : Fin 1 → ℝ)) := by
  refine ⟨one_pos, fun t => θ.val + t • (1 : Fin 1 → ℝ), by simp [model], ?_, fun _ _ => rfl⟩
  apply IsIntegralCurve.isIntegralCurveOn
  intro t
  simpa [model, zeroInput, MathlibExt.Analysis.ODE.ControlAffineAveraging.field] using
    ((hasDerivAt_id' t).smul_const (1 : Fin 1 → ℝ)).const_add θ.val

-- Order zero suffices with this fixed input. Use actual solutions, not assumed output data.
example (θ : model.Θ) : model.GloballyIdentifiableAt θ := by
  apply (model.taylor_tests zeroInput 0 θ).1
  intro θ' h
  apply Subtype.ext
  simpa using (h 1 _ _ (response θ) (response θ') 0).symm

-- Now the parameter is the drift, not the initial state. Order zero cannot see it.
private noncomputable def driftModel : InputAffineModel 1 1 1 1 :=
  { model with
    x₀ := fun _ => 0
    f := fun θ _ => θ
    analytic_x₀ := analyticOnNhd_const
    analytic_f := analyticOnNhd_fst }

example (θ θ' : driftModel.Θ) :
    driftModel.generatingCoeff θ [] = driftModel.generatingCoeff θ' [] ∧
    driftModel.SameTaylorThrough zeroInput 0 θ θ' := by
  refine ⟨rfl, ?_⟩
  rintro T y y' ⟨ht, x, hx, _, hy⟩ ⟨_, x', hx', _, hy'⟩ k
  have h0 := left_mem_Icc.mpr ht.le
  have hk : k.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)
  rw [hk, iteratedDerivWithin_zero, iteratedDerivWithin_zero, hy h0, hy' h0]
  simp [hx, hx', driftModel, model]

-- The first right derivative, included at cutoff one, recovers the parameter.
example (θ : driftModel.Θ) : driftModel.GloballyIdentifiableAt θ := by
  have sol (a : driftModel.Θ) :
      driftModel.IsResponse zeroInput a 1 (fun t => t • a.val) := by
    refine ⟨one_pos, fun t => t • a.val, by simp [driftModel], ?_, fun _ _ => rfl⟩
    apply IsIntegralCurve.isIntegralCurveOn
    intro t
    simpa [driftModel, zeroInput, MathlibExt.Analysis.ODE.ControlAffineAveraging.field] using
      (hasDerivAt_id' t).smul_const a.val
  have deriv (a : Fin 1 → ℝ) : derivWithin (fun t : ℝ => t • a) (Icc 0 1) 0 = a := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const a).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one))
  apply (driftModel.taylor_tests zeroInput 1 θ).1
  intro θ' h
  apply Subtype.ext
  simpa [deriv] using (h 1 _ _ (sol θ) (sol θ') 1).symm

end SeriesIdentifiabilityTest
