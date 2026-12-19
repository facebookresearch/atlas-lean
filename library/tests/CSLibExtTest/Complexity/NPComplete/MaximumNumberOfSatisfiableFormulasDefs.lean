/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MaximumNumberOfSatisfiableFormulasDefs

namespace MetaMathlibExt.Complexity.NPComplete.MaximumNumberOfSatisfiableFormulas

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : MaximumNumberOfSatisfiableFormulasInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : MaximumNumberOfSatisfiableFormulasInstance) :
    maximumNumberOfSatisfiableFormulasDec (bitEncode i) = true ↔
      WellFormed i ∧ MaximumNumberOfSatisfiableFormulasFeasible i := by
  simp [maximumNumberOfSatisfiableFormulasDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : MaximumNumberOfSatisfiableFormulasInstance)
    (h : ¬ WellFormed i) : maximumNumberOfSatisfiableFormulasDec (bitEncode i) = false := by
  simp [maximumNumberOfSatisfiableFormulasDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : maximumNumberOfSatisfiableFormulasDec [true] = false := by
  have h : bitDecode (α := MaximumNumberOfSatisfiableFormulasInstance) [true] = none := rfl
  simp [maximumNumberOfSatisfiableFormulasDec, h]

open Cslib.Logic.LegacyPL

/-- The formulas `x₀` and `¬x₀`: one of them can be satisfied (`K = 1`). -/
example : maximumNumberOfSatisfiableFormulasDec (enc (1, [[[(0, true)]], [[(0, false)]]], 1)) =
    true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, [true], rfl, [[[(0, true)]]], by decide,
    by decide, by unfold CNF.Satisfies CNFClause.Satisfies CNFLiteral.Satisfies; decide⟩

/-- A bound `K = 0` is malformed, so the instance is rejected. -/
example : maximumNumberOfSatisfiableFormulasDec (enc (1, [[[(0, true)]]], 0)) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.MaximumNumberOfSatisfiableFormulas
