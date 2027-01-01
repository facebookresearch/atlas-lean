/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.EulerEstimates

/-!
# Tests of the uniform ideal bounds
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField

example (p : ℕ) : splitMass p 1 = 1 := by
  simp [splitMass, splitPrimes, show Nat.primesLE 1 = ∅ by decide]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

include E in
example (I : Ideal (𝓞 K)) (hi : I ≠ ⊥) :
    (Ideal.absNorm I : ℝ)⁻¹ ≤ 16 * correction ^ 2 * splitMass p (Ideal.absNorm I) ^ 4 := by
  simpa using E.sum_reciprocal_le (Ideal.absNorm I) {I} (by simp [hi])

include E in
example : 1 ≤ correction ^ 2 := by
  simpa using E.sum_three_halves_le 1 {1} (by simp)
