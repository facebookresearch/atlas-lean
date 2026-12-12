/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.HiddenClassForecastRadius
import Mathlib.Tactic

open MathlibExt.GameTheory.HiddenClassForecastRadius

example : IsGreatest {v : ℝ | ∃ r : Bool → ℝ, (∀ k, 0 ≤ r k) ∧ (∑ k, r k)=1 ∧
    (∑ k, (r k - 1 / 2) ^ 2)=v} (1 / 2) := by
  convert worst 1 (by norm_num) (fun _ : Bool => 1 / 2) false (fun _ => le_rfl) using 1; norm_num
