/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.SmallBoxes

open Real MathlibExt.NumberTheory.PrimeClosure

example (θ : ℝ) (N : ℕ) :
    loss N θ 0 = √(1 / (1 + |θ| * N)) := by
  simp [loss]

example (r : ℚ) (N : ℕ) :
    loss N (r : ℝ) r = √((r.den : ℝ) / (r.den.totient : ℝ) ^ 2) := by
  simp [loss]
