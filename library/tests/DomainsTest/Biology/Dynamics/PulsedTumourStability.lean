/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.PulsedTumourStability
import Mathlib.Tactic.NormNum

/-! # Both strict implications and nonnegative starts in the pulsed model -/

namespace DomainsTest.Biology.Dynamics.PulsedTumourStability

open PulsedThreshold

-- With r = 2 and the remaining parameters except the dose equal to one, the threshold is one.
private noncomputable def sample (D : ℝ) (h : 0 < D) : Model :=
  ⟨1, 1, 1, 1, 1, 2, 1, 1, 1, D, by norm_num [h]⟩

example : (sample 2 (by norm_num)).stable ∧ (sample 2 (by norm_num)).attracting :=
  (sample 2 (by norm_num)).threshold.2.2.1 (by norm_num [sample, Model.critical])

example : ¬(sample (1 / 2) (by norm_num)).stable :=
  (sample (1 / 2) (by norm_num)).threshold.2.2.2 (by norm_num [sample, Model.critical])

-- Existence includes the origin and does not require either strict inequality.
example (m : Model) : ∃ u, m.orbit u ∧ u 0 0 = (0, 0) :=
  m.threshold.2.1 (0, 0) le_rfl le_rfl

end DomainsTest.Biology.Dynamics.PulsedTumourStability
