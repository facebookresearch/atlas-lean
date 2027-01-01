/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.SwitchedSystemStability

/-!
# Tests for absolute asymptotic stability of switched linear systems

A family of zero matrices is absolutely asymptotically stable, since every trajectory is `0` from
the first step on; the single identity matrix on `ℝ¹` is not, since its trajectories are constant.
-/

public section

open Filter Topology Matrix

/-- After one step every trajectory of a family of zero matrices is `0`. -/
example {m n : ℕ} (σ : ℕ → Fin m) (x₀ : Fin n → ℝ) (k : ℕ) :
    switchedTrajectory (fun _ => (0 : Matrix (Fin n) (Fin n) ℝ)) σ x₀ (k + 1) = 0 := by
  simp

/-- A family of zero matrices is absolutely asymptotically stable. -/
example {m n : ℕ} :
    IsAbsolutelyAsymptoticallyStable (fun _ : Fin m => (0 : Matrix (Fin n) (Fin n) ℝ)) := by
  intro σ x₀
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp

/-- The identity on `ℝ¹` is not absolutely asymptotically stable: from `x₀ = 1` the trajectory is
constantly `1`. -/
example :
    ¬ IsAbsolutelyAsymptoticallyStable (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro h
  have hconst : ∀ k, switchedTrajectory (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ => 0) (fun _ => 1) k = fun _ => 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [ih]
  have ht := h (fun _ => 0) (fun _ => 1)
  rw [show switchedTrajectory (fun _ : Fin 1 => (1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun _ => 0)
      (fun _ => 1) = fun _ => fun _ => 1 from funext hconst, tendsto_const_nhds_iff] at ht
  exact one_ne_zero (congrFun ht 0)
