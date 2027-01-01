/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FinitePaymentBox
import Mathlib.Tactic

open MathlibExt.GameTheory.FinitePaymentBox

-- With values and quantities both 0 and 1, the top payment can be any number in [0,1].
example (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Truthful 1 (fun k => k) (fun k => k) (fun k => if k=0 then 0 else r) := by
  apply (truthful_iff ..).2
  · intro k hk; interval_cases k; simpa using hr
  all_goals intro i j hij; exact Nat.cast_le.mpr hij
