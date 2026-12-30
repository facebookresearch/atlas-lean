/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.PancakeFlipping

/-!
# The decision language of sorting by prefix reversals

An instance pairs the permutation written as a list with a natural-number flip
budget. Both entries and budget use the binary encoding of natural numbers.
The decision rejects malformed instances and failed decodings.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

/-- Well-formedness of an instance: `π` is a permutation of `1, …, n`. -/
def WellFormed (i : PancakeFlippingInstance) : Prop := i.1.Perm (List.range' 1 i.1.length)

open Classical in
/-- SORTING BY PREFIX REVERSALS (PANCAKE FLIPPING) as a decision problem over bitstrings. -/
noncomputable def pancakeFlippingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PancakeFlippingInstance) x with
  | some i => decide (WellFormed i ∧ PancakeFlippingFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
