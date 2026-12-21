/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.LTLEventuallySatisfiabilityDefs

namespace MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The encoding of an instance, with the instance type fixed for elaboration. -/
private abbrev enc (i : LTLEventuallySatisfiabilityInstance) : List Bool := bitEncode i

private theorem accepts_encoding (i : LTLEventuallySatisfiabilityInstance) :
    ltlEventuallySatisfiabilityDec (bitEncode i) = true ↔
      WellFormed i ∧ LTLEventuallySatisfiabilityFeasible i := by
  simp [ltlEventuallySatisfiabilityDec, bitDecode_bitEncode]

private theorem rejects_malformed (i : LTLEventuallySatisfiabilityInstance)
    (h : ¬ WellFormed i) : ltlEventuallySatisfiabilityDec (bitEncode i) = false := by
  simp [ltlEventuallySatisfiabilityDec, bitDecode_bitEncode, h]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : ltlEventuallySatisfiabilityDec [true] = false := by
  have h : bitDecode (α := LTLEventuallySatisfiabilityInstance) [true] = none := rfl
  simp [ltlEventuallySatisfiabilityDec, h]

open Cslib.LTL

/-- The reader is postfix: `P₀ P₁ ∧` is `P₀ ∧ P₁`, `1` negates, `2` is `F`, and `k + 3` is the
atomic proposition `Pₖ`. -/
example : parse [3, 4, 0] [] = some (Formula.and (Formula.atom 0) (Formula.atom 1)) := rfl

example : parse [3, 1] [] = some (Formula.not (Formula.atom 0)) := rfl

example : parse [3, 2] [] = some (Formula.eventually (Formula.atom 0)) := rfl

/-- A connective without its operands, two formulas left over, and the empty list do not
parse. -/
example : parse [2] [] = none ∧ parse [3, 3] [] = none ∧ parse [] [] = none := ⟨rfl, rfl, rfl⟩

/-- `P₀` holds at the first state of the sequence labelled `{0}` everywhere. -/
example : ltlEventuallySatisfiabilityDec (enc [3]) = true :=
  (accepts_encoding _).2 ⟨by unfold WellFormed; decide, _, rfl, ⟨fun _ => {0}⟩, by
    simp [Word.Satisfies]⟩

/-- A token list that does not parse is malformed, so the instance is rejected. -/
example : ltlEventuallySatisfiabilityDec (enc [3, 3]) = false :=
  rejects_malformed _ (by unfold WellFormed; decide)

end MetaMathlibExt.Complexity.NPComplete.LTLEventuallySatisfiability
