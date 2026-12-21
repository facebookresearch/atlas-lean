/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.GliomaProfile
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Domains.Biology.Dynamics.GliomaProfile Real Set

-- The leading-edge speed threshold includes equality but excludes the opposite sign.
example : ∃ r : ℝ, 0 < r ∧ r ^ 2 - 2 * r + 1 = 0 := by
  rw [exists_pos_decay_rate_iff one_pos, Real.sqrt_one, mul_one]

example : ¬ ∃ r : ℝ, 0 < r ∧ r ^ 2 - (-2) * r + 1 = 0 := by
  rw [exists_pos_decay_rate_iff one_pos, Real.sqrt_one]
  norm_num

-- The state with zero free space and zero proliferating density is stationary.
example : IsReducedProfileOn 1 id (fun u => 1 - u) (fun _ => 0) (fun _ => 0) univ :=
  equilibrium 1 _ _ 0

-- A nonconstant profile with zero birth and constant transfer, starting at p + w = 1.
example (b : ℝ) : ∀ z ∈ Icc (0 : ℝ) b,
    0 < exp (-z) / 2 ∧ 0 < (1 : ℝ) / 2 ∧ exp (-z) / 2 + 1 / 2 ≤ 1 := by
  have h : IsReducedProfileOn 1 (fun _ => 0) (fun _ => 1) (fun z => exp (-z) / 2)
      (fun _ => 1 / 2) (Icc 0 b) := by
    constructor <;> intro z _
    · simpa [neg_div] using (hasDerivAt_id' z).neg.exp.div_const 2
    · simpa using hasDerivAt_const z ((1 : ℝ) / 2)
  have bound := h.pos_and_bounded (K := 0) zero_le_one (by simp) (fun _ _ => ⟨zero_le_one, le_rfl⟩)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at bound
  simpa using bound

#print axioms IsReducedProfileOn
#print axioms equilibrium
#print axioms IsReducedProfileOn.hasDerivAt_sum
#print axioms IsReducedProfileOn.hasDerivAt_totalDensity
#print axioms IsReducedProfileOn.antitoneOn_sum
#print axioms IsReducedProfileOn.pos_and_bounded
#print axioms exists_pos_decay_rate_iff
