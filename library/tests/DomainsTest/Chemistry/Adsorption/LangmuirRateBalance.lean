/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Adsorption.LangmuirRateBalance

open Domains.Chemistry.Adsorption.LangmuirIsotherm

variable {ka kd P : ℝ} (ha : 0 < ka) (hd : 0 < kd)

include ha hd

-- At zero pressure it is the balance law, not the quotient, that identifies coverage.
example (θ : ℝ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ka * 0 * (1 - θ) = kd * θ ↔ θ = 0 :=
  ((langmuirCoverage_rate_balance ha hd (le_refl 0)).2 θ hθ).2.2 rfl

-- Total division cannot introduce a spurious zero-coverage solution at positive pressure.
example (hp : 0 < P) : P * (1 - (0 : ℝ)) / 0 ≠ 1 / (ka / kd) := by
  intro h
  have hz := (((langmuirCoverage_rate_balance ha hd hp.le).2 0 ⟨le_rfl, zero_le_one⟩).2.1 hp).mpr h
  simp [ha.ne', hp.ne'] at hz
