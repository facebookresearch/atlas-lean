/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumQuadraticAssignmentMaximumQuadraticAssignmentMemNP

/-!
# Testing MAXIMUM QUADRATIC ASSIGNMENT membership in NP

A single polynomial-time verifier must distinguish two consecutive thresholds and
reject malformed inputs. Large diagonal entries would change the answer if counted.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumQuadraticAssignment

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MaximumQuadraticAssignment

private def sample (k : ℕ) : MaximumQuadraticAssignmentInstance :=
  (2, [[1, 2], [2, 1]], [[20, 3], [3, 10]], k)

private theorem accepted : maximumQuadraticAssignmentDec (bitEncode (sample 12)) = true := by
  classical
  simp only [maximumQuadraticAssignmentDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, [1, 0], List.Perm.swap 0 1 [], ?_⟩
  · have two (P : ℕ → Prop) : (∀ i < 2, P i) ↔ P 0 ∧ P 1 := by
      refine ⟨fun h => ⟨h 0 (by decide), h 1 (by decide)⟩, ?_⟩
      rintro ⟨h₀, h₁⟩ i hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> assumption
    simp [sample, WellFormed, QuadraticAssignment.WellFormed, IsSymmetric, two, entry]
  · decide

private theorem rejected : maximumQuadraticAssignmentDec (bitEncode (sample 13)) = false := by
  classical
  simp only [maximumQuadraticAssignmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, p, hp, hs⟩
  change p.Perm (List.range 2) at hp
  have hl : p.length = 2 := by simpa using hp.length_eq
  have h (i : ℕ) (hi : i < 2) : p.getD i 0 = 0 ∨ p.getD i 0 = 1 := by
    have hu : p.getD i 0 < 2 := by
      apply List.mem_range.mp
      apply hp.mem_iff.mp
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    omega
  simp only [sample, Finset.sum_filter, Finset.sum_range_succ, Finset.sum_range_zero] at hs
  rcases h 0 (by decide) with h₀ | h₀ <;> rcases h 1 (by decide) with h₁ | h₁ <;>
    rw [h₀, h₁] at hs <;> exact absurd hs (by decide)

private def malformed : MaximumQuadraticAssignmentInstance :=
  (2, [[0, 2], [1, 0]], [[20, 3], [3, 10]], 1)

private theorem asymmetric : maximumQuadraticAssignmentDec (bitEncode malformed) = false := by
  classical
  simp only [maximumQuadraticAssignmentDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨hw, _⟩
  have he := hw.2.1 0 (by decide) 1 (by decide)
  exact absurd he (by decide)

-- The same time and length guarantees apply to every input.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    let accepts := fun x : List Bool => ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)
    accepts (bitEncode (sample 12)) ∧ ¬accepts (bitEncode (sample 13)) ∧
      ¬accepts (bitEncode malformed) ∧ ¬accepts [] := by
  obtain ⟨p, R, hR, h⟩ := maximumQuadraticAssignment_mem_NP
  refine ⟨p, R, hR, (h _).mp accepted, ?_, ?_, ?_⟩
  all_goals dsimp only
  · rw [← h, rejected]
    decide
  · rw [← h, asymmetric]
    decide
  · rw [← h]
    have he : bitDecode (α := MaximumQuadraticAssignmentInstance) [] = none := rfl
    simp [maximumQuadraticAssignmentDec, he]

end CSLibExtTest.Complexity.NPComplete.MaximumQuadraticAssignment
