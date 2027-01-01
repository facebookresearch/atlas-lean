/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Dynamics.Circle.HermanAnalyticLinearization

open MathlibExt.Analysis.HermanProblem290Wanted

example : ∃ α : ℝ, Irrational α ∧ ¬ IsDiophantine α ∧
    ∀ F : AnalyticCircleDiffeo, HasRotationNumber F.toLift α →
      ∃ H : AnalyticCircleDiffeo, ∀ x, H.toLift (F.toLift x) = H.toLift x + α :=
  conjecture_holds

example (α : ℝ) : ∃ F : AnalyticCircleDiffeo, HasRotationNumber F.toLift α := by
  let F : AnalyticCircleDiffeo :=
    { toLift := fun x => x + α
      invLift := fun x => x - α
      analytic_to := analyticOn_univ.mpr fun _ _ => analyticAt_id.add analyticAt_const
      analytic_inv := analyticOn_univ.mpr fun _ _ => analyticAt_id.sub analyticAt_const
      lift_periodic := fun x => by ring
      inv_periodic := fun x => by ring
      left_inv := fun x => add_sub_cancel_right x α
      right_inv := fun x => sub_add_cancel x α
      strictly_mono := fun _ _ h => add_lt_add_left h α }
  refine ⟨F, fun x => ?_⟩
  have h : ∀ n : ℕ, F.toLift^[n] x = x + n * α := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Nat.cast_succ]
      change x + n * α + α = _
      ring
  apply Filter.Tendsto.congr' _ (show Filter.Tendsto (fun _ : ℕ => α) Filter.atTop (nhds α)
    from tendsto_const_nhds)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  rw [h, add_sub_cancel_left, mul_div_cancel_left₀ _ (by positivity : (n : ℝ) ≠ 0)]

example : ¬ IsDiophantine 0 := by
  rintro ⟨γ, hγ, τ, _, h⟩
  have h0 := h 0 1 le_rfl
  simp at h0
  exact hγ.not_ge h0
