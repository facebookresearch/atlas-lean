/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IteratedShuffleMembershipMemNP

/-!
# Tests for iterated shuffle membership
-/

open MetaMathlibExt.Complexity.NPComplete.IteratedShuffleMembership
open MetaMathlibExt.Complexity.NPComplete.ShuffleOfSeveralStrings (shuffleAll)
open MetaMathlibExt.BitstringEncoding

-- Two copies of `01`, interleaved rather than concatenated.
private theorem interleaved :
    iteratedShuffleMembershipDec (bitEncode ([0, 0, 1, 1], [0, 1])) = true := by
  classical
  simp only [iteratedShuffleMembershipDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], 2, [0, 1], rfl, [0, 1],
    ⟨[0, 1], rfl, [], rfl, .left 0 (.left 1 .nil)⟩,
    .left 0 (.right 0 (.left 1 (.right 1 .nil)))⟩

-- The polynomial-time verifier has an accepting certificate for the interleaving,
-- but none within its bound for the same letters in an impossible order.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ y : List Bool, y.length ≤ p.eval (bitEncode ([0, 0, 1, 1], [0, 1])).length ∧
      R (bitEncode ([0, 0, 1, 1], [0, 1]), y)) ∧
    ∀ y : List Bool, y.length ≤ p.eval (bitEncode ([1, 0, 0, 1], [0, 1])).length →
      R (bitEncode ([1, 0, 0, 1], [0, 1]), y) = false := by
  obtain ⟨p, R, hR, spec⟩ := iteratedShuffleMembership_mem_NP
  refine ⟨p, R, hR, (spec _).mp interleaved, ?_⟩
  intro y hy
  rw [Bool.eq_false_iff]
  intro h
  have hd := (spec (bitEncode ([1, 0, 0, 1], [0, 1]))).mpr ⟨y, hy, h⟩
  simp only [iteratedShuffleMembershipDec, bitDecode_bitEncode, decide_eq_true_eq] at hd
  obtain ⟨m, h⟩ := hd.2
  change [1, 0, 0, 1] ∈ shuffleAll (List.replicate m [0, 1]) at h
  generalize [0, 0, 1] = t at h
  induction m generalizing t with
  | zero => cases h
  | succ m ih =>
    rw [List.replicate_succ] at h
    obtain ⟨a, ha, b, hb, hs⟩ := Cslib.Language.mem_shuffle.mp h
    change a = [0, 1] at ha
    subst a
    cases hs with
    | right _ _ => exact ih _ hb

-- Zero copies are allowed, but both words must still be over the alphabet.
example : IteratedShuffleMembershipFeasible ([], [2]) := ⟨0, rfl⟩
example : IteratedShuffleMembershipFeasible ([], []) := ⟨0, rfl⟩
example : iteratedShuffleMembershipDec (bitEncode (([] : List ℕ), [3])) = false := by
  classical
  simp [iteratedShuffleMembershipDec, WellFormed]

-- An unterminated frame and an alternative representation of the letter `2`.
example : iteratedShuffleMembershipDec [true] = false := rfl
example : iteratedShuffleMembershipDec (delimit (delimit [false]) ++ bitEncode [2]) = true := by
  classical
  have hd : bitDecode (α := IteratedShuffleMembershipInstance)
      (delimit (delimit [false]) ++ bitEncode [2]) = some ([2], [2]) := by decide
  simp only [iteratedShuffleMembershipDec, hd, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], 1, [2], rfl, [], rfl, .left 2 .nil⟩
