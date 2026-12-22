/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanMemNP

/-!
# Tests of NP membership for unit jobs with time lags

Check aliasing of start times and the offset column, then extract one verifier for a
noncanonical deadline, a repeated arc and a truncated input.
-/

namespace CSLibExtTest.Complexity.NPComplete.ChainsTimeLagsUnitMakespanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
open MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
  (IsOneProcessorSchedule)

-- Both payloads denote time two. Distinct bit strings must not allow a collision.
example : distinct (delimit [false] ++ delimit [false, true]) = false := by
  have hd : bitDecode (α := List ℕ) (delimit [false] ++ delimit [false, true]) =
      some [2, 2] := by decide
  rw [Bool.eq_false_iff, ne_eq, distinct_iff hd]
  decide

-- An offset strictly below the successor's start still has to equal the actual sum.
example (d : ℕ) : verify
    (bitEncode (([1, 1], [(0, 1, 2)], 4) : ChainsTimeLagsUnitMakespanInstance),
      bitEncode (([0, 3], [0], [1], [d]) : Cert)) = true ↔ d = 2 := by
  simp only [verify, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
    check_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [Valid, columns, respects, offset]

-- Two unit jobs, no arcs, deadline two written with an implicit high bit.
private def tight := delimit (bitEncode ([1, 1] : List ℕ)) ++ [false, false]

private theorem tight_yes : chainsTimeLagsUnitMakespanDec tight = true := by
  have hd : bitDecode (α := ChainsTimeLagsUnitMakespanInstance) tight =
      some ([1, 1], [], 2) := by decide
  simp only [chainsTimeLagsUnitMakespanDec, hd, decide_eq_true_eq]
  refine ⟨⟨by decide, by decide, by decide, by decide, ?_⟩, fun j => j.val,
    by unfold IsOneProcessorSchedule; decide, by simp, by decide⟩
  intro j h
  cases h with
  | single h => simp [Arc] at h
  | tail _ h => simp [Arc] at h

-- Both copies of the arc admit the same schedule, but their source occurs twice.
private def repeated : ChainsTimeLagsUnitMakespanInstance := ([1, 1], [(0, 1, 0), (0, 1, 0)], 2)

private theorem repeated_no : chainsTimeLagsUnitMakespanDec (bitEncode repeated) = false := by
  have bad : ¬ WellFormed repeated := fun h => absurd h.2.2.1 (by decide)
  simp [chainsTimeLagsUnitMakespanDec, bad]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w, w.length ≤ p.eval tight.length ∧ R (tight, w) = true) ∧
    ∀ x ∈ [bitEncode repeated, [true]], ∀ w : List Bool,
      w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := chainsTimeLagsUnitMakespan_mem_NP
  refine ⟨p, R, hR, (h _).mp tight_yes, ?_⟩
  intro x hx w hw
  have no : chainsTimeLagsUnitMakespanDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact repeated_no
    · have hd : bitDecode (α := ChainsTimeLagsUnitMakespanInstance) [true] = none := rfl
      simp [chainsTimeLagsUnitMakespanDec, hd]
  exact Bool.eq_false_iff.mpr fun hw' => Bool.false_ne_true (no ▸ (h x).mpr ⟨w, hw, hw'⟩)

end CSLibExtTest.Complexity.NPComplete.ChainsTimeLagsUnitMakespanMemNP
