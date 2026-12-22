/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# WEAK PARTITION with coefficients bounded by K: NP membership tests

For `K = 2` the tests show that `[2, 3, 4]` is a yes-instance, with the coefficients `2, 0, -1`,
and that `[1, 3, 9]` is a no-instance. They show that a verifier that the membership gives for
`K = 2` accepts a short certificate of `[2, 3, 4]`, and that every verifier with the property
that the membership states for `K = 2` rejects every short certificate of `[1, 3, 9]`. They show
that `[2, 3, 4]`, with the size `2` written as the noncanonical payload `false`, is accepted for
`K = 2`. For `K = 0` they apply the membership for every natural number `K` and show that
`[1, 1]` is rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.WeakPartitionBoundedCoefficientsMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance)
open MetaMathlibExt.Complexity.NPComplete.WeakPartition (WellFormed)
open MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

-- The coefficients `2, 0, -1`, all between `-2` and `2`, balance `[2, 3, 4]`.
private theorem two_three_four : WeakPartitionBoundedCoefficientsFeasible 2 [2, 3, 4] := by
  let x : Fin 3 → ℤ := fun j => if j = 0 then 2 else if j = 2 then -1 else 0
  have hx : x 0 = 2 := rfl
  refine ⟨x, fun h => by simpa [hx] using congrFun h 0, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [x]
  · simp [x, Fin.sum_univ_three]

-- With every coefficient between `-2` and `2`, `x₀ + 3 x₁ + 9 x₂ = 0` forces `x₂ = 0`, then
-- `x₁ = 0` and `x₀ = 0`.
private theorem one_three_nine : ¬ WeakPartitionBoundedCoefficientsFeasible 2 [1, 3, 9] := by
  intro ⟨x, hne, hle, heq⟩
  have key : x 0 + 3 * x 1 + 9 * x 2 = 0 := by
    have h3 : ∑ j : Fin 3, x j * (([1, 3, 9] : List ℕ).get j : ℤ) = 0 := heq
    rw [Fin.sum_univ_three] at h3
    simpa [mul_comm] using h3
  have bnd (j : Fin 3) : -2 ≤ x j ∧ x j ≤ 2 := by
    simpa using abs_le.mp (hle j)
  obtain ⟨l₀, u₀⟩ := bnd 0
  obtain ⟨l₁, u₁⟩ := bnd 1
  obtain ⟨l₂, u₂⟩ := bnd 2
  have : x 2 = 0 := by omega
  have : x 1 = 0 := by omega
  have : x 0 = 0 := by omega
  exact hne (funext fun j => by fin_cases j <;> assumption)

-- A verifier that the membership for `K = 2` gives accepts a short certificate of `[2, 3, 4]`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode ([2, 3, 4] : PartitionInstance)).length ∧
        R (bitEncode ([2, 3, 4] : PartitionInstance), w) = true := by
  obtain ⟨p, R, hR, h⟩ := weakPartitionBoundedCoefficients_mem_NP 2 (by decide)
  have hw : WellFormed ([2, 3, 4] : PartitionInstance) := by simp [WellFormed]
  exact ⟨p, R, hR, (h _).mp (by
    simp [weakPartitionBoundedCoefficientsDec, bitDecode_bitEncode, hw, two_three_four])⟩

-- Any `p` and `R` with the property that the membership states for `K = 2` reject every
-- certificate of `[1, 3, 9]` within the length bound.
example (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (hR : ∀ y, weakPartitionBoundedCoefficientsDec 2 y = true ↔
      ∃ w : List Bool, w.length ≤ p.eval y.length ∧ R (y, w) = true)
    (w : List Bool) (hw : w.length ≤ p.eval (bitEncode ([1, 3, 9] : PartitionInstance)).length) :
    R (bitEncode ([1, 3, 9] : PartitionInstance), w) = false := by
  rw [← Bool.not_eq_true]
  intro hrw
  have := (hR _).mpr ⟨w, hw, hrw⟩
  simp [weakPartitionBoundedCoefficientsDec, bitDecode_bitEncode, one_three_nine] at this

-- The payload `false` is a noncanonical binary code of `2`, so the raw string with the payloads
-- `false`, `true, true` and `false, false, true` lists the sizes `2, 3, 4`; it is accepted for
-- `K = 2`.
private theorem noncanonical_two :
    bitDecode (α := PartitionInstance)
        (delimit [false] ++ delimit [true, true] ++ delimit [false, false, true]) =
      some [2, 3, 4] := by
  decide

example : weakPartitionBoundedCoefficientsDec 2
    (delimit [false] ++ delimit [true, true] ++ delimit [false, false, true]) = true := by
  have hw : WellFormed ([2, 3, 4] : PartitionInstance) := by simp [WellFormed]
  unfold weakPartitionBoundedCoefficientsDec
  rw [noncanonical_two]
  simp [hw, two_three_four]

-- For `K = 0` the membership for every natural number `K` applies, and the problem rejects
-- `[1, 1]`: only the zero vector has all coefficients `0`.
example : weakPartitionBoundedCoefficientsDec 0 ∈ Cslib.Complexity.NP ∧
    weakPartitionBoundedCoefficientsDec 0 (bitEncode ([1, 1] : PartitionInstance)) = false := by
  refine ⟨weakPartitionBoundedCoefficientsDec_mem_NP 0, ?_⟩
  have hf : ¬ WeakPartitionBoundedCoefficientsFeasible 0 [1, 1] := by
    rintro ⟨x, hx, hb, -⟩
    apply hx
    funext j
    simpa using hb j
  simp [weakPartitionBoundedCoefficientsDec, bitDecode_bitEncode, hf]

end CSLibExtTest.Complexity.NPComplete.WeakPartitionBoundedCoefficientsMemNP
