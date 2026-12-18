/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersMemNP
import Mathlib.Tactic.FinCases

/-!
# CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS NP membership tests

The tests take two candidates, one registered voter who prefers candidate `1` and two unregistered
voters who prefer candidate `0`: candidate `0` becomes the Condorcet winner when both are added,
which bound `2` allows and bound `1` does not. They reject instances with a vote that repeats a
candidate, a distinguished candidate out of range and a bound above the number of unregistered
voters, and an undecodable bit string, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

-- Two candidates; the registered vote `1 ≻ 0`, the unregistered votes `0 ≻ 1` twice; `c = 0`.
private abbrev inst (k : ℕ) : CondorcetConstructiveControlByAddingVotersInstance :=
  (2, [[1, 0]], [[0, 1], [0, 1]], 0, k)

private theorem wellFormed_inst {k : ℕ} (hk : 0 < k) (hk' : k ≤ 2) : WellFormed (inst k) := by
  refine ⟨?_, ?_, ?_, hk, hk'⟩ <;> dsimp only [inst] <;> decide

-- With both unregistered voters added, two of the three voters prefer `0` to `1`.
private theorem accepted : condorcetConstructiveControlByAddingVotersDec (bitEncode (inst 2)) =
    true := by
  classical
  simp only [condorcetConstructiveControlByAddingVotersDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  refine ⟨wellFormed_inst (by decide) le_rfl, [[0, 1], [0, 1]], List.Sublist.refl _, le_rfl, ?_⟩
  intro a d ha hda
  have ha0 : a = 0 := Fin.ext ha
  subst ha0
  have hd1 : d = 1 := by
    revert d
    decide
  subst hd1
  have hsub : ({1, 2} : Finset (Fin 3)) ⊆ supporters (profile 2 [[1, 0], [0, 1], [0, 1]]) 0 1 := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rw [supporters, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hi with rfl | rfl <;> exact Or.inl (by decide)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (by decide)] at hcard
  change Fintype.card (Fin 3) < 2 * (supporters (profile 2 [[1, 0], [0, 1], [0, 1]]) 0 1).card
  rw [Fintype.card_fin]
  omega

-- With at most one unregistered voter added, the registered voter, who prefers `1`, is not
-- outvoted.
private theorem rejected : condorcetConstructiveControlByAddingVotersDec (bitEncode (inst 1)) =
    false := by
  classical
  simp only [condorcetConstructiveControlByAddingVotersDec, bitDecode_bitEncode,
    decide_eq_false_iff_not]
  rintro ⟨-, W', -, hlen, hwin⟩
  have h := hwin 0 1 rfl (by decide)
  change Fintype.card (Fin ([[1, 0]] ++ W').length) < 2 * _ at h
  rw [Fintype.card_fin] at h
  -- The first voter does not support `0` against `1`.
  have hsub : supporters (profile 2 ([[1, 0]] ++ W')) 0 1 ⊆
      Finset.univ.erase ⟨0, by simp⟩ := by
    intro i hi
    rw [supporters, Finset.mem_filter] at hi
    refine Finset.mem_erase.2 ⟨fun h0 => ?_, Finset.mem_univ _⟩
    subst h0
    exact absurd hi.2 (show ¬ ([1, 0].idxOf 0 < [1, 0].idxOf 1 ∨
      ([1, 0].idxOf 0 = [1, 0].idxOf 1 ∧ (0 : ℕ) < 1)) by decide)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
  simp only [List.length_append, List.length_cons, List.length_nil] at h hcard
  dsimp only [inst] at hlen
  omega

-- A vote that repeats a candidate, a distinguished candidate out of range and a bound above the
-- number of unregistered voters make the instance malformed.
example : condorcetConstructiveControlByAddingVotersDec
    (bitEncode ((2, [[0, 0]], [[0, 1]], 0, 1) :
      CondorcetConstructiveControlByAddingVotersInstance)) = false := by
  have h : ¬ WellFormed ((2, [[0, 0]], [[0, 1]], 0, 1) :
      CondorcetConstructiveControlByAddingVotersInstance) := by
    unfold WellFormed; decide
  simp [condorcetConstructiveControlByAddingVotersDec, bitDecode_bitEncode, h]

example : condorcetConstructiveControlByAddingVotersDec
    (bitEncode ((2, [[1, 0]], [[0, 1]], 2, 1) :
      CondorcetConstructiveControlByAddingVotersInstance)) = false := by
  have h : ¬ WellFormed ((2, [[1, 0]], [[0, 1]], 2, 1) :
      CondorcetConstructiveControlByAddingVotersInstance) := by
    unfold WellFormed; decide
  simp [condorcetConstructiveControlByAddingVotersDec, bitDecode_bitEncode, h]

example : condorcetConstructiveControlByAddingVotersDec
    (bitEncode ((2, [[1, 0]], [[0, 1]], 0, 2) :
      CondorcetConstructiveControlByAddingVotersInstance)) = false := by
  have h : ¬ WellFormed ((2, [[1, 0]], [[0, 1]], 0, 2) :
      CondorcetConstructiveControlByAddingVotersInstance) := by
    unfold WellFormed; decide
  simp [condorcetConstructiveControlByAddingVotersDec, bitDecode_bitEncode, h]

example : condorcetConstructiveControlByAddingVotersDec [true] = false := by
  have hd : bitDecode (α := CondorcetConstructiveControlByAddingVotersInstance) [true] = none :=
    rfl
  simp [condorcetConstructiveControlByAddingVotersDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (inst 2)).length ∧
      R (bitEncode (inst 2), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (inst 1)).length →
      R (bitEncode (inst 1), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := condorcetConstructiveControlByAddingVoters_mem_NP
  refine ⟨p, R, hR, (h _).mp accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (inst 1), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersMemNP
