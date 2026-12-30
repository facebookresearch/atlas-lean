/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.TissuePair
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Signed cross-covariance, singular laws and gene aggregation -/

open Domains.Biology.StatisticalGenetics
open TissuePair ProbabilityTheory Matrix

private noncomputable def opposite : Traits := ⟨1, 1, 0, 0, -1, 0, -1⟩

-- A negative shared component is a covariance, not a number to square a second time.
example :
    let I := (1 : Matrix (Fin 2) (Fin 2) ℝ)
    cov[fun x => x (0, 0), fun x => x (1, 0); law I I opposite] = -1 := by
  intro I
  have hc : (cis opposite).PosSemidef := by
    let u : Fin 2 → ℝ := ![1, -1]
    have h : cis opposite = vecMulVec u (star u) := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [cis, opposite, u, vecMulVec]
    rw [h]
    exact posSemidef_vecMulVec_self_star u
  have ht : transG opposite = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [transG, opposite]
  have hr : TissuePair.residual opposite = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [TissuePair.residual, inherited, opposite]
  have h := covarianceBlocks I I opposite PosSemidef.one PosSemidef.one
    (fun _ => by simp [I]) (fun _ => by simp [I]) hc (ht.symm ▸ PosSemidef.zero)
    (hr.symm ▸ PosSemidef.zero)
  rw [h.2.1, (h.2.2.2 0 0).2.2, ite_eq_left rfl]
  rfl

-- The same perfect anticorrelation excludes an ordinary positive definite density fit.
example (y : Fin 2 × Fin 2 → ℝ) : opposite ∉ fits 1 1 y := by
  intro h
  let e := fun i : Fin 2 => (i, (0 : Fin 2))
  have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
  have hd := (h.1.submatrix he).det_pos
  norm_num [Matrix.det_fin_two, e, W, cis, transG, TissuePair.residual, inherited, opposite] at hd

-- A residual correlation contributes within a person but not across people.
example :
    let p : Traits := ⟨0, 0, 0, 0, 0, 0, 1 / 2⟩
    let V := W (n := 2) 1 1 p
    V (0, 0) (1, 0) = 1 / 2 ∧ V (0, 0) (1, 1) = 0 := by
  norm_num [W, cis, transG, TissuePair.residual, inherited]

example : meanRatio ![opposite, ⟨0, 0, 1 / 2, 1 / 2, 0, -1 / 2, -1 / 2⟩] = some (1 / 2) ∧
    meanShare ![opposite, ⟨0, 0, 1 / 2, 1 / 2, 0, -1 / 2, -1 / 2⟩] = some (2 / 3) := by
  norm_num [meanRatio, meanShare, Fin.sum_univ_two, Fin.exists_fin_two, inherited, opposite]

example : meanRatio ![⟨0, 0, 0, 0, 0, 0, 0⟩] = none := by
  simp [meanRatio, inherited]
