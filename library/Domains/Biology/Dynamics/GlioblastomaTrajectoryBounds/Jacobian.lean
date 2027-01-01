/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GlioblastomaTrajectoryBounds.Field
import Domains.Biology.Dynamics.GlioblastomaTrajectoryBounds.LocalStability
import MathlibExt.LinearAlgebra.Matrix.HurwitzBlockTriangular
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local stability at the tumor-free equilibrium

Only the Jacobian entries that determine the diagonal factors of the characteristic
polynomial are needed. The calculation uses the model in the ambient real space.

## References

* [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
  targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§2, equation (1) and Theorems 1–4)
  (not read; unverified)][anderson2024glioblastoma].
-/

public section

namespace Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLocallyAsymptoticallyStableOn)
open Matrix Set

variable {P : Parameters} {s : ℝ}

private lemma smooth (P : Parameters) (s : ℝ) : ContDiffAt ℝ 1 P.rhs (equilibrium s) := by
  have hρ := P.ρ_pos
  have hd : 1 + P.ρ * s * s ≠ 0 := by rw [mul_assoc, ← sq]; positivity
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1 (fun x : State =>
      P.lam * x 0 * (1 - x 0 / P.cMax) - P.η * x 1 * x 0) _
    fun_prop
  · change ContDiffAt ℝ 1 (fun x : State =>
      (P.aT + P.sT * x 1 * x 0) / (1 + P.ρ * x 1 * (x 1 + P.εC * x 0)) -
        P.r * x 1 * x 2 - P.dT * x 1) _
    fun_prop (disch := simp [equilibrium, hd])
  · change ContDiffAt ℝ 1 (fun x : State =>
      P.sM * x 0 + P.α * x 0 / (P.q + x 0) - P.dM * x 2) _
    fun_prop (disch := simp [equilibrium, P.q_pos.ne'])

private lemma jacobian_hurwitz (P : Parameters) (hs : 0 < s) (h : P.lam < P.η * s) :
    (fderiv ℝ P.rhs (equilibrium s)).toLinearMap.toMatrix'.IsHurwitz := by
  let J := (fderiv ℝ P.rhs (equilibrium s)).toLinearMap.toMatrix'
  let e := fun j : Fin 3 => (Pi.single j 1 : State)
  let v := fun (j : Fin 3) (t : ℝ) => equilibrium s + t • e j
  have vz (j) : v j 0 = equilibrium s := by simp [v]
  have dv (j) : HasDerivAt (v j) (e j) 0 := by
    simpa only [one_smul] using HasDerivAt.const_add (equilibrium s)
      ((hasDerivAt_id' (0 : ℝ)).smul_const (e j))
  have coord (j i) := hasDerivAt_pi.mp (dv j) i
  have entry (j i) : HasDerivAt (fun t => P.rhs (v j t) i) (J i j) 0 := by
    have hf := ((smooth P s).differentiableAt one_ne_zero).hasFDerivAt
    have hu : HasFDerivAt P.rhs (fderiv ℝ P.rhs (equilibrium s)) (v j 0) := by rwa [vz]
    exact hasDerivAt_pi.mp (hu.comp_hasDerivAt 0 (dv j)) i
  have cRow (j) : J 0 j = (P.lam - P.η * s) * e j 0 := by
    have dC := coord j 0
    have dT := coord j 1
    have H := ((dC.const_mul P.lam).mul ((dC.div_const P.cMax).const_sub 1)).sub
      ((dT.const_mul P.η).mul dC)
    refine ((entry j 0).unique H).trans ?_
    simp [vz, equilibrium]
    ring
  have mRow (j) : J 2 j = P.sM * e j 0 + P.α * e j 0 * P.q / P.q ^ 2 - P.dM * e j 2 := by
    have dC := coord j 0
    have hq : P.q + v j 0 0 ≠ 0 := by simp [vz, equilibrium, P.q_pos.ne']
    have H := ((dC.const_mul P.sM).add ((dC.const_mul P.α).div (dC.const_add P.q) hq)).sub
      ((coord j 2).const_mul P.dM)
    refine ((entry j 2).unique H).trans ?_
    simp [vz, equilibrium]
  have hρ := P.ρ_pos
  have tDiag : J 1 1 = -(P.aT * (2 * P.ρ * s)) / (1 + P.ρ * s * s) ^ 2 - P.dT := by
    have dC := coord 1 0
    have dT := coord 1 1
    have dM := coord 1 2
    have num := (((dT.const_mul P.sT).mul dC).const_add P.aT)
    have den := (((dT.const_mul P.ρ).mul (dT.add (dC.const_mul P.εC))).const_add 1)
    have hd : 1 + P.ρ * v 1 0 1 * (v 1 0 1 + P.εC * v 1 0 0) ≠ 0 := by
      simp only [vz, equilibrium, Matrix.cons_val_one, Matrix.cons_val_zero,
        mul_zero, add_zero]
      positivity
    have H := ((num.div den hd).sub ((dT.const_mul P.r).mul dM)).sub (dT.const_mul P.dT)
    refine ((entry 1 1).unique H).trans ?_
    simp [vz, equilibrium, e]
    ring
  have h00 : J 0 0 < 0 := by simpa [cRow, e] using sub_neg.mpr h
  have h22 : J 2 2 < 0 := by simpa [mRow, e] using P.dM_pos
  -- In the order C, M, T the last column vanishes off the diagonal.
  let σ := Equiv.swap (1 : Fin 3) 2
  have hspec : spectrum ℂ ((J.submatrix σ σ).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (J.map (algebraMap ℝ ℂ)) :=
    AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ σ.symm) (J.map (algebraMap ℝ ℂ))
  change J.IsHurwitz
  unfold Matrix.IsHurwitz
  rw [← hspec]
  apply Matrix.isHurwitz_of_col_two_eq_zero (J.submatrix σ σ)
  · change J 0 1 = 0
    simp [cRow, e]
  · change J 2 1 = 0
    simp [mRow, e]
  · change J 1 1 < 0
    rw [tDiag]
    have := P.aT_pos
    exact sub_neg.mpr (lt_trans (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity))
      (by positivity)) P.dT_pos)
  · exact add_neg h00 h22
  · change 0 < J 0 0 * J 2 2 - J 0 2 * J 2 0
    have h02 : J 0 2 = 0 := by simp [cRow, e]
    rw [h02, zero_mul, sub_zero]
    exact mul_pos_of_neg_of_neg h00 h22

/-- For the positive equilibrium root `s`, the strict inequality `λ < η s` gives local
asymptotic stability of `(0,s,0)` in the full real state space, not just for positive starts. -/
theorem local_stability (hs : Root P s) (h : P.lam < P.η * s) :
    IsLocallyAsymptoticallyStableOn P.rhs univ (equilibrium s) :=
  stable_of_hurwitz_at ((root_and_stationary P).2 s hs) (smooth P s)
    (jacobian_hurwitz P hs.1 h)

end Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound
