/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BalancedBicliqueMemNP
import CSLibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination.Membership

/-! # Tests for the BALANCED BICLIQUE verifier -/

namespace CSLibExtTest.Complexity.NPComplete.BalancedBicliqueMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.BalancedBiclique
open MetaMathlibExt.Complexity.NPComplete.CombinatorialAuctionWinnerDetermination (gcOK gcOK_frames)

/-- Both orientations occur, and the extra edge within the left side is allowed. -/
private abbrev square : BalancedBicliqueInstance :=
  (4, [(0, 2), (3, 0), (2, 1), (1, 3), (0, 1)], 2)

private theorem check (i : BalancedBicliqueInstance) (a b : List ℕ) :
    verify (bitEncode i, bitEncode (a, b)) = true ↔ WellFormed i ∧ Sides i a b :=
  verify_iff (bitDecode_bitEncode i) (bitDecode_bitEncode (a, b))

example : verify (bitEncode square, bitEncode (([0, 1], [2, 3]) : List ℕ × List ℕ)) = true := by
  rw [check]
  unfold WellFormed Sides
  decide

/-- Repetition cannot substitute for a second vertex even when all cross edges exist. -/
example : verify (bitEncode square, bitEncode (([0, 0], [2, 3]) : List ℕ × List ℕ)) = false := by
  rw [Bool.eq_false_iff, Ne, check]
  unfold WellFormed Sides
  decide

/-- Both diagonal pairs are present but a missing off-diagonal edge invalidates the sides. -/
example : verify (bitEncode ((4, [(0, 2), (1, 3)], 2) : BalancedBicliqueInstance),
    bitEncode (([0, 1], [2, 3]) : List ℕ × List ℕ)) = false := by
  rw [Bool.eq_false_iff, Ne, check]
  unfold WellFormed Sides
  decide

/-- Distinct raw spellings of `2` still collide in the range and distinctness check. -/
example : gcOK [true, true] ([[false], [false, true]].map delimit).flatten = false := by
  rw [Bool.eq_false_iff, Ne, gcOK_frames]
  decide

/-- A truncated certificate is rejected even for a yes-instance. -/
example : verify (bitEncode square, [true]) = false := by
  have h : bitDecode (α := List ℕ × List ℕ) [true] = none := rfl
  simp [verify, h]

/-- The public NP bound works even at zero vertices and side size zero. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool,
        w.length ≤ p.eval (bitEncode ((0, [], 0) : BalancedBicliqueInstance)).length ∧
        R (bitEncode ((0, [], 0) : BalancedBicliqueInstance), w) = true := by
  obtain ⟨p, R, hp, h⟩ := balancedBiclique_mem_NP
  refine ⟨p, R, hp, (h _).mp ?_⟩
  simp only [balancedBicliqueDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, ∅, ∅, rfl, rfl, by simp, by simp⟩

end CSLibExtTest.Complexity.NPComplete.BalancedBicliqueMemNP
