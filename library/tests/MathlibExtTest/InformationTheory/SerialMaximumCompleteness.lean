/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SerialMaximumCompleteness
import Mathlib.Tactic

open Finset InformationTheory

-- For pairs sampled without replacement, unbiased estimation of the *square*
-- of every endpoint forces the value 77/2 when the observed maximum is five.
example (f : ℕ → ℝ) (unbiased : ∀ N : ℕ, 1 < N →
    (∑ j ∈ range N, (j.choose 1 : ℝ) * f (j + 1)) / N.choose 2 = (N : ℝ)^2) :
    f 5 = 77 / 2 := by
  have h := (serial_maximum_completeness 1 (fun N => (N : ℝ)^2)).1 f
  have atFive := h.mp unbiased 4 (by decide)
  norm_num [Nat.choose] at atFive ⊢
  linarith
