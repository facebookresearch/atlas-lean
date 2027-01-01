/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Planning.MotionPlanning.SamplingPlanners.RepairedRadius

namespace Cslib.Planning.MotionPlanning.SamplingPlanners.RepairedRRTStar

/-! # Tests for point-goal RRT* with the repaired radius

Concrete checks: zero iterations give the root alone, the root has cost `0`, steering
within reach returns the sample, and steering out of reach travels exactly the limit.
-/

/-- Zero iterations output exactly the tree with the root alone. -/
theorem test_isRun_zero {d : ℕ} (S : Setting d) (ω : ℕ → EuclideanSpace ℝ (Fin d))
    (T : Tree (EuclideanSpace ℝ (Fin d))) :
    S.IsRun ω 0 T ↔ T = Tree.root S.problem.qI := by
  constructor
  · rintro ⟨Ts, h0, -, rfl⟩
    exact h0
  · rintro rfl
    exact ⟨fun _ => Tree.root S.problem.qI, rfl, fun i hi => absurd hi (Nat.not_lt_zero i),
      rfl⟩

/-- The root of the initial tree has cost `0`. -/
theorem test_cost_root (s : ℝ) : (Tree.root s).cost 0 = 0 := by
  simp [Tree.cost, Tree.pathTo, Tree.chain, Tree.root, polyLength]

/-- Steering returns the sample when it is within reach. -/
theorem test_steer_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : ℝ}
    {u q : E} (h : dist u q ≤ η) : steer η u q = q := by
  rw [steer, ite_eq_left h]

/-- Steering out of reach travels exactly the steering limit. -/
theorem test_dist_steer_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {η : ℝ}
    (hη : 0 ≤ η) {u q : E} (h : η < dist u q) : dist u (steer η u q) = η := by
  have hpos : 0 < dist u q := hη.trans_lt h
  rw [steer, ite_eq_right (not_le.mpr h), dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hη hpos.le), ← dist_eq_norm',
    div_mul_cancel₀ _ hpos.ne']

end Cslib.Planning.MotionPlanning.SamplingPlanners.RepairedRRTStar
