/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinimumTestSetSizeTwoMemNP

/-!
# MINIMUM TEST SET with tests of size at most 2: NP membership tests

The tests decide the tests `{0, 1}` and `{1, 2}` on `{0, 1, 2, 3}`, which separate every pair
together but not alone, an instance with no elements, a test listed twice and a test listed in
decreasing order, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumTestSetSizeTwoMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSet
  (MinimumTestSetInstance MinimumTestSetFeasible)
open MetaMathlibExt.Complexity.NPComplete.MinimumTestSetSizeTwo

-- The pattern of the private `feasible_iff_sublists` of main's `MinimumTestSetSizeTwoDefs` tests:
-- feasibility ranges over the finitely many sublists of the tests.
private theorem feasible_iff_sublists (i : MinimumTestSetInstance) :
    MinimumTestSetFeasible i ↔ ∃ T ∈ i.2.1.sublists, T.length ≤ i.2.2 ∧
      ∀ a < i.1, ∀ b < i.1, a ≠ b → ∃ s ∈ T, (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s) := by
  simp only [MinimumTestSetFeasible, List.mem_sublists]

-- The tests `{0, 1}` and `{1, 2}` separate every pair of `{0, 1, 2, 3}`.
private def twoTests : MinimumTestSetInstance := (4, [[0, 1], [1, 2]], 2)

set_option synthInstance.maxSize 1024 in
private theorem twoTests_accepted : minimumTestSetSizeTwoDec (bitEncode twoTests) = true := by
  simp only [minimumTestSetSizeTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed MinimumTestSet.WellFormed twoTests; decide, [[0, 1], [1, 2]],
    by decide, by decide, by unfold twoTests; decide⟩

-- One of them alone leaves the two elements outside it unseparated.
private def oneTest : MinimumTestSetInstance := (4, [[0, 1], [1, 2]], 1)

set_option synthInstance.maxSize 4096 in
private theorem oneTest_rejected : minimumTestSetSizeTwoDec (bitEncode oneTest) = false := by
  simp only [minimumTestSetSizeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, hf⟩
  rw [feasible_iff_sublists] at hf
  revert hf
  unfold oneTest
  decide

-- With no elements there is no pair to separate.
example : minimumTestSetSizeTwoDec
    (bitEncode ((0, [[]], 1) : MinimumTestSetInstance)) = true := by
  simp only [minimumTestSetSizeTwoDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed MinimumTestSet.WellFormed; decide, [], List.nil_sublist _,
    by decide, fun a ha => absurd ha (Nat.not_lt_zero a)⟩

-- A test listed twice is malformed.
example : minimumTestSetSizeTwoDec
    (bitEncode ((2, [[0], [0]], 1) : MinimumTestSetInstance)) = false := by
  simp only [minimumTestSetSizeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed MinimumTestSet.WellFormed; decide)

-- A test listed in decreasing order is malformed.
example : minimumTestSetSizeTwoDec
    (bitEncode ((2, [[1, 0]], 1) : MinimumTestSetInstance)) = false := by
  simp only [minimumTestSetSizeTwoDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  exact fun h => absurd h.1 (by unfold WellFormed MinimumTestSet.WellFormed; decide)

-- Adapted from the last example of the tests of `ConjunctiveBooleanQueryMemNP`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode twoTests).length ∧
      R (bitEncode twoTests, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode oneTest).length →
      R (bitEncode oneTest, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := minimumTestSetSizeTwo_mem_NP
  refine ⟨p, R, hR, (h _).mp twoTests_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode oneTest, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [oneTest_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MinimumTestSetSizeTwoMemNP
