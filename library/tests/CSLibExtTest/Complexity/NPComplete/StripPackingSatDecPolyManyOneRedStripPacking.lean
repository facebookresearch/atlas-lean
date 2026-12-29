/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StripPackingSatDecPolyManyOneRedStripPacking
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for the reduction from SAT to strip packing

Two unit clauses on the same variable are consistent exactly when their polarities agree.
The same reduction must also reject an unterminated formula length.
-/

namespace CSLibExtTest.Complexity.NPComplete.StripPackingSatDecPolyManyOneRedStripPacking

open Cslib.CookLevin
open Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.StripPacking

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    (∀ (n : ℕ) (a b : Bool),
      stripPackingDec (f (encodeCNF [[(n, a)], [(n, b)]])) = true ↔ a = b) ∧
    stripPackingDec (f [true]) = false := by
  obtain ⟨f, htime, hdec⟩ := satDec_polyManyOneRed_stripPacking
  refine ⟨f, htime, ?_, ?_⟩
  · intro n a b
    rw [← hdec, satDec_encodeCNF]
    constructor
    · rintro ⟨v, hv⟩
      have ha : v n = a := by simpa using hv [(n, a)] (by simp)
      have hb : v n = b := by simpa using hv [(n, b)] (by simp)
      exact ha.symm.trans hb
    · rintro rfl
      exact ⟨fun _ => a, by simp⟩
  · rw [← hdec]
    exact satDec_of_decodeCNF_eq_none rfl

end CSLibExtTest.Complexity.NPComplete.StripPackingSatDecPolyManyOneRedStripPacking
