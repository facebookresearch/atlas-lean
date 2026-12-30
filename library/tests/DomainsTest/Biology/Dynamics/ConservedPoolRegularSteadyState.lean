/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ConservedPoolRegularSteadyState

open Matrix Filter Topology
open MathlibExt.Biology.Dynamics.SystemsBiology WantedExt.Biology.ReducedCoordinatesWanted

-- At rank zero every coordinate is conserved. Even a constant state must match the totals.
example {m : ℕ} (s T : Fin m → ℝ) (e₀ : Fin 1 → ℝ) :
    IsConservedPoolRegularSteadyState (0 : Matrix (Fin m) (Fin 1) ℝ)
      (0 : Matrix (Fin m) (Fin 0) ℝ) 1 0 (fun _ _ ↦ 0) (fun _ ↦ s) e₀ T ↔ s = T := by
  constructor
  · intro h
    simpa using h.steady.self_of_nhds.2
  · rintro rfl
    refine ⟨?_, by simp, differentiableAt_const _, fun _ ↦ differentiableAt_const _,
      Eventually.of_forall fun _ ↦ by simp, ?_⟩
    · refine ⟨linearIndependent_empty_type, by simp,
        Matrix.linearIndependent_rows_of_isUnit isUnit_one, ?_⟩
      rw [← Matrix.col_transpose, ← Matrix.range_mulVecLin]
      simp
    · rw [Subsingleton.elim (conservedPoolReducedJacobian _ _ _ _ _) 1]
      exact isUnit_one

-- In full rank, identity coordinates and an empty pool matrix recover full-state regularity.
example {m : ℕ} (f : Fin m → (Fin m → ℝ) → ℝ) (σ : (Fin m → ℝ) → Fin m → ℝ)
    (e₀ : Fin m → ℝ) (T : Fin 0 → ℝ) :
    IsConservedPoolRegularSteadyState (q := m) 1 1 (0 : Matrix (Fin 0) (Fin m) ℝ) 1 f σ e₀ T ↔
      IsRegularSteadyState 1 f σ e₀ := by
  have h : IsConservedPoolPresentation (q := m) (1 : Matrix (Fin m) (Fin m) ℝ) 1
      (0 : Matrix (Fin 0) (Fin m) ℝ) := by
    refine ⟨Matrix.linearIndependent_cols_of_isUnit isUnit_one, (Matrix.range_mulVecLin _).symm,
      linearIndependent_empty_type, ?_⟩
    simp
  exact (conservedPoolRegularSteadyState_spec 1 1 0 1 (by simp) (by simp) h (by simp)
    f σ e₀).2 rfl T
