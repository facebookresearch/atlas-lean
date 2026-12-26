/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.CurrentFluctuationBoundUncertaintyRelation

/-! # Generalized currents with zero weight and with force as weight -/

open WantedExt.Biology.Biophysics.CurrentFluctuationBoundWanted
open Filter Topology

variable {N : ℕ} (r : Fin N → Fin N → ℝ)

-- A zero weight cannot realize any nonzero current, even if all rates are positive.
example (x : ℝ) (hx : x ≠ 0) : generalizedRate r 0 x = ⊤ := by
  simp [generalizedRate, generalizedCurrent, hx.symm]

-- With force as weight, the mean is the entropy production itself.
example (π : Fin N → ℝ) (h : Setting r π) (hσ : 0 < entropyRate r π)
    (hdiff : ∀ᶠ x in 𝓝 (entropyRate r π),
      DifferentiableAt ℝ (fun y => (generalizedRate r (force r π) y).toReal) x)
    (c : ℝ) (hc : 0 < c)
    (h2 : HasDerivAt (deriv fun y => (generalizedRate r (force r π) y).toReal) c
      (entropyRate r π)) :
    2 * c * entropyRate r π ≤ 1 := by
  have hmean : generalizedCurrent r (force r π) (meanCurrent r π) = entropyRate r π := by
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hb := uncertainty_relation r π h (force r π) (hmean ▸ hσ.ne')
    (by rwa [hmean]) c hc (by rwa [hmean])
  rw [hmean] at hb
  field_simp at hb
  linarith
