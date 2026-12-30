/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetPackingIndSetDecPolyManyOneRedSetPacking
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import Mathlib.Data.Fintype.Powerset

namespace CSLibExtTest.Complexity.NPComplete.SetPackingIndSetDecPolyManyOneRedSetPacking

open Cslib.Complexity Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.SetPacking

-- The path has independent endpoints and the triangle has no independent pair.
-- The other two inputs have a missing delimiter and a missing pair bit, respectively.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    setPackingDec (f (encodeKG 2 3 [false, true, true])) = true ∧
    setPackingDec (f (encodeKG 2 3 [true, true, true])) = false ∧
    setPackingDec (f [true, false, true]) = false ∧
    setPackingDec (f (encodeKG 0 3 [false, false])) = false := by
  obtain ⟨f, hf, hcorrect⟩ := indSetDec_polyManyOneRed_setPacking
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩ <;> rw [← hcorrect]
  · exact (KGVerify.indSetDec_iff _).mpr ⟨[true, false, true], by decide, by decide⟩
  · rw [Bool.eq_false_iff, ne_eq, indSetDec, kgDec_encodeKG_eq_true]
    intro h
    have he := (KGVerify.indep_iff 3 2 [true, true, true]).mp h.2
    unfold KGVerify.SetOk at he
    revert he
    decide
  · exact kgDec_of_decodeKG_eq_none (by decide)
  · rw [Bool.eq_false_iff, ne_eq, indSetDec, kgDec_encodeKG_eq_true]
    exact fun h => (by decide : ¬ [false, false].length = (pairs 3).length) h.1

end CSLibExtTest.Complexity.NPComplete.SetPackingIndSetDecPolyManyOneRedSetPacking
