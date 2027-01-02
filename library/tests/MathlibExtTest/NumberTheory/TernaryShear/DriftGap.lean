/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.DriftGap

/-! # The parameter cannot run through an entire nontrivial linear pencil -/

open MathlibExt.NumberTheory.TernaryShear

example {ε : ℝ} (he : 0 < ε) {y : Mat} (hy : IsUnit y.det) :
    ¬ ∀ s, Gap ε (pull (J + E s) y) := by
  intro h
  exact one_ne_zero (pencil_zero he hy continuous_id rfl h 1)
