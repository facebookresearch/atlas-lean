/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ClickomaniaDefs

/-!
# CLICKOMANIA with two colors and two columns: definitions

These are the definitions that the `theorem_wanted` statements of
`WantedExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumnsWanted` use, moved here from that
module so that their proofs can import them from `CSLibExt`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns

open MetaMathlibExt.Complexity.NPComplete.Clickomania

/-- Well-formedness of an instance: a well-formed CLICKOMANIA board (a full rectangle with at
least one block) with at most two columns and at most two colors. -/
def WellFormed (B : Board) : Prop :=
  Clickomania.WellFormed B ∧ B.length ≤ 2 ∧ ∃ a b : ℕ, ∀ col ∈ B, ∀ x ∈ col, x = a ∨ x = b

open Classical in
/-- CLICKOMANIA with two colors and two columns as a decision problem over bitstrings. -/
noncomputable def clickomaniaTwoColorsTwoColumnsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Board) x with
  | some i => decide (WellFormed i ∧ ClickomaniaFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ClickomaniaTwoColorsTwoColumns
