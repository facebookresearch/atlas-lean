/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SmoothLipschitzTests
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open scoped ContDiff NNReal in
example (f : ℝ → ℝ) (h : LipschitzWith 1 f) : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    ∀ x, |g x - f x| ≤ 1 / 4 := by
  obtain ⟨_,C⟩ := smooth_lipschitz_tests
  obtain ⟨g,s,b,_⟩ := C 1 f h (1/4) (by norm_num)
  exact ⟨g,s,by simpa using b⟩

-- The same witness at scale 1/4 also satisfies the derivative bounds for j = 0 (first
-- derivative, bound C 0) and j = 2 (third derivative, bound C 2 / (1/4)² = 16 C 2).
open scoped ContDiff NNReal in
example : ∃ C : ℕ → ℝ≥0, ∀ f : ℝ → ℝ, LipschitzWith 1 f → ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    (∀ x, |g x - f x| ≤ 1 / 4) ∧ (∀ x, |iteratedDeriv 1 g x| ≤ C 0) ∧
    ∀ x, |iteratedDeriv 3 g x| ≤ 16 * C 2 := by
  obtain ⟨C,hC⟩ := smooth_lipschitz_tests
  refine ⟨C, fun f h => ?_⟩
  obtain ⟨g,s,b,d⟩ := hC 1 f h (1/4) (by norm_num)
  refine ⟨g, s, fun x => by simpa using b x, fun x => by simpa using d 0 x, fun x => ?_⟩
  have := d 2 x
  norm_num at this
  linarith
