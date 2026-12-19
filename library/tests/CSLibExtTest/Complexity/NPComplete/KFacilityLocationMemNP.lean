/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KFacilityLocationMemNP

/-!
# K-FACILITY LOCATION NP membership tests

The tests decide an instance whose single facility meets the bound, the same instance with a bound
one larger, and an encoding of the first instance that writes its bound in a second way, and they
extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.KFacilityLocationMemNP

open MetaMathlibExt MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.KFacilityLocation

-- With profits `[[3, 0], [0, 4]]`, the single facility `1` earns `0 + 4 = 4`.
private def meets : KFacilityLocationInstance := ([[3, 0], [0, 4]], 1, 4)

private theorem meets_accepted : kFacilityLocationDec (bitEncode meets) = true := by
  simp only [kFacilityLocationDec, bitDecode_bitEncode, decide_eq_true_eq]
  unfold meets
  exact ⟨by unfold WellFormed; decide, {1}, by decide, by unfold profit; decide⟩

-- A single facility earns at most `4`, below the bound `5`.
private def misses : KFacilityLocationInstance := ([[3, 0], [0, 4]], 1, 5)

private theorem misses_rejected : kFacilityLocationDec (bitEncode misses) = false := by
  simp only [kFacilityLocationDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, F, hcard, hprofit⟩
  obtain ⟨f, rfl⟩ := Finset.card_eq_one.1 hcard
  revert f hprofit
  unfold profit misses
  decide

-- The encoding of `meets` with the bound written `[false, false]` instead of its canonical binary
-- code `[false, false, true]`: the binary decoder reads both as `4`.
private def meetsRaw : List Bool :=
  delimit (bitEncode ([[3, 0], [0, 4]] : List (List ℕ))) ++
    (delimit (bitEncode (1 : ℕ)) ++ [false, false])

example : meetsRaw ≠ bitEncode meets := by decide

private theorem meetsRaw_accepted : kFacilityLocationDec meetsRaw = true := by
  have hd : bitDecode (α := KFacilityLocationInstance) meetsRaw = some meets := by decide
  rw [← meets_accepted]
  simp only [kFacilityLocationDec, hd, bitDecode_bitEncode]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode meets).length ∧
      R (bitEncode meets, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval meetsRaw.length ∧ R (meetsRaw, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode misses).length →
      R (bitEncode misses, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := kFacilityLocation_mem_NP
  refine ⟨p, R, hR, (h _).mp meets_accepted, (h _).mp meetsRaw_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode misses, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [misses_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.KFacilityLocationMemNP
