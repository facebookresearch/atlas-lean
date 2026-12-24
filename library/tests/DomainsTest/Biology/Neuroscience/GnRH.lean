/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.GnRH

/-!
# Tests for scaling and threshold passage in a GnRH network
-/

noncomputable section

open Biology.Neuroscience.GnRH Set

-- One resting neuron with a sharp reset gate above its constant calcium level.
private def resting : Parameters 1 where
  size_pos := by decide
  τ := 1
  ε := 1 / 10
  δ := 10
  γ := 5
  a₁ := 1
  a₂ := 0
  caBas := 1
  caDesyn := 2
  τCa := 1
  τCa_pos := one_pos
  k := fun _ => 1
  η := fun _ => 0
  fall := fun _ => 0
  rise := fun _ => 0
  reset := fun c => if 0 < c then 1 else 0

private theorem resting_solution (s : Set ℝ) :
    IsSolutionOn resting 1 2 3 s (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 1) Real.exp := by
  intro t _
  constructor
  · intro j
    refine ⟨?_, ?_, ?_⟩ <;> norm_num [resting]
    · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    · exact (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
    · exact (hasDerivAt_const t (1 : ℝ)).hasDerivWithinAt
  · convert (Real.hasDerivAt_exp t).hasDerivWithinAt (s := s) using 1
    norm_num [resting]

example : IsSolutionOn resting 2 4 (3 / 2) univ (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ => 1) (fun t => 2 * Real.exp t) := by
  convert (scale_iff (α := 2) (by norm_num)).mp (resting_solution univ) using 1 <;> norm_num

example : Real.exp (Real.log 2) = 2 ∧ ∀ t ∈ Ico 0 (Real.log 2), Real.exp t < 2 := by
  have h := IsSolutionOn.firstHit one_pos (by norm_num : (1 : ℝ) < 2)
    (by norm_num [resting] : 0 < resting.τ * resting.ε * resting.δ)
    (resting_solution _) Real.exp_zero (by intros; norm_num [resting])
  norm_num [resting, offTime] at h
  simpa using h.2

example : offTime 2 1 (Real.log 3 / (2 * 1 * 5)) 1 3 = 5 := by
  simpa only [div_one] using (tuneOffTime (σ₀ := 1) (σOn := 3) (τ := 2) (ε := 1) (T := 5)
    one_pos (by norm_num) (by norm_num) one_pos (by norm_num)).2
