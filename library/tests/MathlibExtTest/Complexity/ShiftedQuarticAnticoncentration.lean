/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ShiftedQuarticAnticoncentration
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (w X : Bool → ℝ) (h : ∀ i, 0 ≤ w i) (s : (∑ i, w i) = 1)
    (c : (∑ i, w i * X i) = 0) (v : (∑ i, w i * (X i)^2) = 1) :=
  shifted_quartic_anticoncentration w X h s c 1 v (by norm_num) ⟨1 / 2, by norm_num, by norm_num⟩
