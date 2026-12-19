/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.StationaryIterationConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Matrix.Normed

/-!
# Tests for convergence of stationary iterations

The examples exercise nonzero forcing for a contraction, a nonsingular splitting,
the failure of universal convergence for the identity, algebra-norm bounds, and empty matrices.
-/

open Filter
open scoped Matrix.Norms.Operator Topology

namespace MathlibExtTest.Analysis.StationaryIterationConvergence

private noncomputable def contraction : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • 1

private noncomputable def operatorAlgebraNorm :
    AlgebraNorm ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  toFun := norm
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  mul_le' := norm_mul_le
  eq_zero_of_map_eq_zero' _ := norm_eq_zero.mp
  smul' := norm_smul

private theorem contraction_norm : operatorAlgebraNorm contraction = 1 / 2 := by
  change ‖(1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = _
  norm_num [norm_smul, norm_div]

private theorem contraction_radius : spectralRadius ℂ contraction < 1 :=
  (WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence
    contraction).2.2.2.2 ⟨operatorAlgebraNorm, by rw [contraction_norm]; norm_num⟩

example :
    (∃! x : Fin 2 → ℂ, x = contraction.mulVec x + (fun _ ↦ 1)) ∧
    Tendsto (fun k : ℕ ↦ (fun x ↦ contraction.mulVec x + (fun _ ↦ 1))^[k] 0)
      atTop (𝓝 (fun _ ↦ 2)) ∧
    ∀ k : ℕ, (fun x ↦ contraction.mulVec x + (fun _ ↦ 1))^[k] 0 - (fun _ ↦ 2) =
      (contraction ^ k).mulVec (0 - (fun _ ↦ 2)) := by
  obtain ⟨xstar, hx, ht⟩ :=
    ((WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence
      contraction).1 contraction_radius).2 (fun _ ↦ 1)
  have hfixed : (fun _ : Fin 2 ↦ (2 : ℂ)) =
      contraction.mulVec (fun _ ↦ 2) + (fun _ ↦ 1) := by
    funext i
    norm_num [contraction, Matrix.smul_mulVec, Matrix.one_mulVec]
  have heq : xstar = (fun _ ↦ 2) := (hx.2 _ hfixed).symm
  subst xstar
  exact ⟨⟨_, hx.1, hx.2⟩, ht 0⟩

private noncomputable def splitting : Matrix.Splitting (1 : Matrix (Fin 2) (Fin 2) ℂ) where
  left := (2 : ℂ) • 1
  right := 1
  isUnit_left_det := by
    apply isUnit_iff_ne_zero.mpr
    norm_num [Matrix.det_smul]
  sub_eq := by
    rw [two_smul]
    exact add_sub_cancel_left _ _

private theorem splitting_matrix : splitting.iterationMatrix = contraction := by
  simp [splitting, Matrix.Splitting.iterationMatrix, Matrix.inv_smul, contraction]

example :
    (∀ b x₀ : Fin 2 → ℂ, ∃ l : Fin 2 → ℂ,
      Tendsto (fun k : ℕ ↦ (splitting.step b)^[k] x₀) atTop (𝓝 l)) ∧
    spectralRadius ℂ splitting.iterationMatrix < 1 := by
  have hr : spectralRadius ℂ splitting.iterationMatrix < 1 := by
    rw [splitting_matrix]
    exact contraction_radius
  exact ⟨((WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence
    contraction).2.2.1 _ splitting).mpr hr, hr⟩

example : ¬ ∃ l : Fin 2 → ℂ,
    Tendsto (fun k : ℕ ↦ (fun x ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec x +
      (fun _ ↦ 1))^[k] 0) atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hs := (tendsto_add_atTop_iff_nat 1).mpr hl
  simp only [Function.iterate_succ_apply', Matrix.one_mulVec] at hs
  have ht := hl.add_const (fun _ : Fin 2 ↦ (1 : ℂ))
  simp only [Matrix.one_mulVec] at ht
  have hzero : l 0 = l 0 + 1 := congrFun (tendsto_nhds_unique hs ht) 0
  exact one_ne_zero (add_left_cancel (hzero.symm.trans (add_zero _).symm))

example : ¬ (∀ f x₀ : Fin 2 → ℂ, ∃ l : Fin 2 → ℂ,
    Tendsto (fun k : ℕ ↦ (fun x ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ).mulVec x + f)^[k] x₀)
      atTop (𝓝 l)) := by
  intro h
  have hr :=
    (WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence
      (1 : Matrix (Fin 2) (Fin 2) ℂ)).2.1 h
  rw [spectrum.spectralRadius_one] at hr
  exact lt_irrefl _ hr

example : spectralRadius ℂ contraction ≤ ENNReal.ofReal (1 / 2) := by
  simpa only [contraction_norm] using
    (WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence
      contraction).2.2.2.1 operatorAlgebraNorm

private noncomputable def singularSplitting :
    Matrix.Splitting (0 : Matrix (Fin 2) (Fin 2) ℂ) where
  left := 1
  right := 1
  isUnit_left_det := by simp
  sub_eq := sub_self _

example : ¬ (∀ b x₀ : Fin 2 → ℂ, ∃ l : Fin 2 → ℂ,
    Tendsto (fun k : ℕ ↦ (singularSplitting.step b)^[k] x₀) atTop (𝓝 l)) := by
  intro h
  have hr :=
    ((WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence
      contraction).2.2.1 _ singularSplitting).mp h
  simp only [singularSplitting, Matrix.Splitting.iterationMatrix, inv_one, mul_one,
    spectrum.spectralRadius_one] at hr
  exact lt_irrefl _ hr

example : IsUnit (1 - (0 : Matrix (Fin 0) (Fin 0) ℂ)).det :=
  ((WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence
    (0 : Matrix (Fin 0) (Fin 0) ℂ)).1 (by simp)).1

end MathlibExtTest.Analysis.StationaryIterationConvergence
