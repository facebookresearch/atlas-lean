/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.PrimeLayers

/-! # The split between two consecutive levels -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (L : ℝ) (h : 0 < L) (c : ℕ → ℂ) (t : ℝ) :
    block c (levelPrimes 1 L 0) t =
      block c (primeLayer 1 L 0) t + block c (levelPrimes 1 L 1) t := by
  simpa using block_split (b := 1) one_pos h (i := 0) (J := 1) (by decide) c t

example (L : ℝ) (h : 0 < L) :
    ∑ p ∈ primeLayer 1 L 0, (p : ℝ)⁻¹ ≤ 128 :=
  layer_reciprocal one_pos h 0

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
