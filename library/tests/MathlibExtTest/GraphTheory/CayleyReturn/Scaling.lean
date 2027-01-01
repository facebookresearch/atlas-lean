/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CayleyReturn.Scaling
import Mathlib.Tactic.Positivity

open MathlibExt.GraphTheory.CayleyReturn

example {d p h q t l : ℕ} (D : Dimensions d p h) (hm : Margins d p h q t l) :
    0 ≤ allowance q h 0 ∧ allowance q h 0 ≤ (t : ℝ) ^ 65 := by
  exact ⟨by unfold allowance; positivity, hm.allowance_le D⟩
