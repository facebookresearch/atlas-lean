/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.SlidingMemoryCaputo

/-! # Tests for sliding-memory fractional differentiation -/

open SlidingMemoryCaputo

example (f : ℝ → ℝ) (L t : ℝ) : caputo L 1 f t = deriv f t := by simp [caputo]

example (L α t c : ℝ) : caputo L α (fun _ ↦ c) t = 0 := caputo_const ..

example (α t : ℝ) (hα : α ≠ 1) (f : ℝ → ℝ) : caputo 0 α f t = 0 := by
  simp [caputo, hα]

example {f : ℝ → ℝ} (hp : Function.Periodic f 3) :
    Function.Periodic (caputo (1 / 2) (2 / 3) f) 3 := periodic hp _ _
