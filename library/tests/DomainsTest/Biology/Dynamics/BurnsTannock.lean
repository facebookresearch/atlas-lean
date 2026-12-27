/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.BurnsTannock
import Mathlib.Tactic.NormNum

/-! # Tests for the Burns–Tannock stem cell equation -/

open Domains.Biology.Dynamics.BurnsTannock Set

-- The rate at zero is f, including for nonintegral positive Hill exponents.
example (f θ s : ℝ) (hθ : 0 < θ) (hs : 0 < s) : entryRate f θ s 0 = f := by
  rw [entryRate, Real.zero_rpow hs.ne', add_zero, mul_div_cancel_right₀ _
    (Real.rpow_pos_of_pos hθ s).ne']

-- The delayed input initially comes from the left endpoint of the history.
example {f θ s κ A τ : ℝ} {φ Q : ℝ → ℝ} (hτ : 0 < τ) (h : IsSolution f θ s κ A τ φ Q) :
    HasDerivWithinAt Q (-(κ + entryRate f θ s (Q 0)) * Q 0 +
      A * entryRate f θ s (φ (-τ)) * φ (-τ)) (Ici 0) 0 := by
  have hleft : Q (-τ) = φ (-τ) := h.eqOn_history ⟨le_rfl, neg_nonpos.mpr hτ.le⟩
  simpa only [zero_sub, hleft] using h.hasDerivWithinAt 0 le_rfl

-- At amplification 3/2 the parameters below put the positive equilibrium at half effect.
example : steadyLevel 4 1 1 1 (Real.log (4 / 3)) 1 = 1 ∧
    IsSolution 4 1 1 1 (amplification (Real.log (4 / 3)) 1) 1 (fun _ => 1) (fun _ => 1) := by
  rw [isSolution_const_iff]
  norm_num [steadyLevel, amplification, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3),
    entryRate]

-- At the threshold the constant zero path remains a solution, but the unit path does not.
example : IsSolution 2 1 1 1 (3 / 2) 1 0 0 ∧
    ¬IsSolution 2 1 1 1 (3 / 2) 1 (fun _ => 1) (fun _ => 1) := by
  refine ⟨isSolution_zero .., ?_⟩
  rw [isSolution_const_iff]
  norm_num [entryRate]
