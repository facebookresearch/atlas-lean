/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.DecodedSearch

/-!
# Tests for search relations of decoded instances

The relation on `Bool` codes whose only valid instance code is `true`, solved by the answer code
`false`: the encoding `[true]` of `true` has exactly the answer `[false]`, while the encoding
`[false]` of the invalid code `false`, and the empty bitstring, which decodes to no code, have
exactly the empty answer.
-/

namespace CSLibExtTest.Computability.Complexity.DecodedSearch

open MetaMathlibExt.BitstringEncoding Cslib.Complexity

/-- The instance code `true` is valid, and the answer code `false` solves it. -/
private noncomputable abbrev R : Cslib.SearchProblemsWanted.SearchRel :=
  decodedSearch (α := Bool) (β := Bool) (fun b => b = true) fun _ _ c => c = false

private theorem valid_answer (y : List Bool) : R [true] y = true ↔ y = [false] := by
  have hs : bitDecode (α := Bool) [true] = some true := rfl
  refine (decodedSearch_eq_true_iff_of_valid (Valid := fun b => b = true)
    (Sol := fun _ _ (c : Bool) => c = false) hs rfl y).trans ⟨?_, ?_⟩
  · rintro ⟨c, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨false, rfl, rfl⟩

example : R [true] [false] = true := (valid_answer _).2 rfl

example : R [true] [true] = false :=
  Bool.eq_false_iff.2 fun h => absurd ((valid_answer _).1 h) (by decide)

example : R [true] [] = false :=
  Bool.eq_false_iff.2 fun h => absurd ((valid_answer _).1 h) (by decide)

private theorem invalid_answer {s : List Bool}
    (hs : ∀ I : Bool, bitDecode s = some I → ¬ I = true) (y : List Bool) :
    R s y = true ↔ y = [] :=
  decodedSearch_eq_true_iff_of_not_valid hs y

/-- `[false]` decodes to the invalid code `false`. -/
private theorem false_invalid : ∀ I : Bool, bitDecode [false] = some I → ¬ I = true := by
  intro I hI
  have h : bitDecode (α := Bool) [false] = some false := rfl
  rw [h, Option.some.injEq] at hI
  simp [← hI]

example : R [false] [] = true := (invalid_answer false_invalid _).2 rfl

example : R [false] [false] = false :=
  Bool.eq_false_iff.2 fun h => absurd ((invalid_answer false_invalid _).1 h) (by decide)

/-- The empty bitstring decodes to no code, so its only answer is the empty bitstring. -/
example : R [] [] = true := by
  have h : bitDecode (α := Bool) [] = none := rfl
  exact (invalid_answer (fun I hI => absurd (h.symm.trans hI) (by simp)) _).2 rfl

end CSLibExtTest.Computability.Complexity.DecodedSearch
