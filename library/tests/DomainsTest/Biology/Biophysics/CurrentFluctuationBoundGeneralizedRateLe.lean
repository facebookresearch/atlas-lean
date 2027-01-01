/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.CurrentFluctuationBoundGeneralizedRateLe

/-!
# Tests of the generalized current bound

Check the force specialization, the stationary value, and the infeasible case of zero weights.
-/

open WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted

variable {N : ℕ} (r : Fin N → Fin N → ℝ) (π : Fin N → ℝ)

example (h : Setting r π) (hentropy : entropyRate r π ≠ 0) (x : ℝ) :
    generalizedRate r (force r π) x ≤ ENNReal.ofReal ((x - entropyRate r π) ^ 2 /
      (4 * entropyRate r π)) := by
  have heq : generalizedCurrent r (force r π) (meanCurrent r π) = entropyRate r π :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hb := generalizedRate_le r π h (force r π) (by rwa [heq]) x
  rw [heq] at hb
  refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
  field_simp

example (h : Setting r π) (d : Fin N → Fin N → ℝ)
    (hd : generalizedCurrent r d (meanCurrent r π) ≠ 0) :
    generalizedRate r d (generalizedCurrent r d (meanCurrent r π)) = 0 := by
  apply le_antisymm _ bot_le
  simpa using generalizedRate_le r π h d hd (generalizedCurrent r d (meanCurrent r π))

example (x : ℝ) (hx : x ≠ 0) : generalizedRate r (fun _ _ => 0) x = ⊤ := by
  simp [generalizedRate, generalizedCurrent, hx.symm]
