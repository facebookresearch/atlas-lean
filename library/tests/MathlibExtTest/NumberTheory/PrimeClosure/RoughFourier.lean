/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.RoughFourier

open Finset MathlibExt.NumberTheory.PrimeClosure
open scoped FourierTransform

example (N : ℕ) {Y : ℝ} (hy : 1 ≤ Y) :
    ∃ L : ℝ, 0 < L ∧ ((rough N Y).card : ℝ) ≤
      (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) * (2 * N) +
      L * (∏ p ∈ ⌊Y⌋₊.primesLE, (1 - (p : ℝ)⁻¹)) * N + (Y ^ 4) ^ 2 * 2 := by
  obtain ⟨_, L, _, hl, h⟩ := rough_small
  refine ⟨L, hl, ?_⟩
  simpa using h N 0 Y 0 0 (by simpa) (by simp)
