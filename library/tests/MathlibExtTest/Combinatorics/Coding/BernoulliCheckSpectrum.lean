/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.BernoulliCheckSpectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Endpoint, fair, and biased check-matrix laws -/

namespace MathlibExtTest.Combinatorics.Coding.BernoulliCheckSpectrum

open MathlibExt.Combinatorics.Coding.BernoulliCheckSpectrum Finset Matrix

private noncomputable def expected (p : ℝ) (hp : p ∈ Set.Icc 0 1) (w : ℕ) :=
  ∑ H : Matrix (Fin 2) (Fin 3) (ZMod 2), (matrixLaw 2 3 p hp H).toReal *
    ((univ.filter (fun x : Fin 3 → ZMod 2 ↦ hammingNorm x = w ∧ H *ᵥ x = 0)).card : ℝ)

private theorem formula (p : ℝ) (hp : p ∈ Set.Icc 0 1) (w : ℕ) :
    expected p hp w = Nat.choose 3 w * ((1 + (1 - 2 * p) ^ w) / 2) ^ 2 :=
  expected_weight_count 2 3 w hp

-- At p=0 every word passes; at p=1 only even weights pass. At p=1/2 each nonzero word
-- passes two checks with probability 1/4, but the zero word always passes.
example : expected 0 (by constructor <;> norm_num) 2 = 3 := by norm_num [formula, Nat.choose]
example : expected 1 (by constructor <;> norm_num) 1 = 0 := by norm_num [formula, Nat.choose]
example : expected 1 (by constructor <;> norm_num) 2 = 3 := by norm_num [formula, Nat.choose]
example : expected (1 / 2) (by constructor <;> norm_num) 2 = 3 / 4 := by
  norm_num [formula, Nat.choose]
example (p : ℝ) (hp : p ∈ Set.Icc 0 1) : expected p hp 0 = 1 := by simp [formula]

-- At p=1/4 an even check on two active bits has probability 5/8. There are three such
-- messages, so the two-row expectation is 3(5/8)^2, not the unbiased 3/4.
example : expected (1 / 4) (by constructor <;> norm_num) 2 = 75 / 64 := by
  norm_num [formula, Nat.choose]

-- The sum of the expected singleton counts is 3/4, hence some matrix in the support
-- excludes all nonzero words of weight one.
example : ∃ H : Matrix (Fin 2) (Fin 3) (ZMod 2),
    matrixLaw 2 3 (1 / 2) (by constructor <;> norm_num) H ≠ 0 ∧
    ∀ x : Fin 3 → ZMod 2, x ≠ 0 → H *ᵥ x = 0 → 1 < hammingNorm x := by
  apply exists_no_low_weight
  norm_num [Nat.choose]

end MathlibExtTest.Combinatorics.Coding.BernoulliCheckSpectrum
