/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.HuxleyMoments

/-! # Moments of the Huxley crossbridge model: examples -/

open Domains.Biology.Physiology.HuxleyMoments

-- Every raw moment of the zero attachment field is `0`.
example (k : ℕ) (t : ℝ) : rawMoment (fun _ _ => 0) k t = 0 := by
  simp [rawMoment]

-- The zeroth binding moment is the total binding rate.
example (f : ℝ → ℝ) : bindingMoment f 0 = ∫ x, f x := by
  simp [bindingMoment]
