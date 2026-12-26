/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.QuadraticEuler

/-!
# Tests of the reciprocal ideal bound
-/

open MathlibExt.NumberTheory.SquarefullSums

open NumberField

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (E : Imaginary p K)

include E in
example {T : ℕ} (s : Finset (Ideal (𝓞 K))) (hs : ∀ I ∈ s, I ≠ 0 ∧ Ideal.absNorm I ≤ T) :
    ∑ I ∈ s, (Ideal.absNorm I : ℝ)⁻¹ ≤
      ∏ q ∈ Nat.primesLE T, ((1 - (localNorm p q : ℝ)⁻¹)⁻¹) ^ 2 := by
  simpa [Real.rpow_neg_one] using E.euler_bound (r := 1) zero_lt_one T s hs

include E in
example (s : Finset (Ideal (𝓞 K))) (hs : ∀ I ∈ s, I ≠ 0 ∧ Ideal.absNorm I ≤ 1) :
    ∑ I ∈ s, (Ideal.absNorm I : ℝ)⁻¹ ≤ 1 := by
  have h : Nat.primesLE 1 = ∅ := by decide
  simpa [h, Real.rpow_neg_one] using E.euler_bound (r := 1) zero_lt_one 1 s hs
