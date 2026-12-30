/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MacroDataCompressionDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Relation

/-!
# Definitions for external macro data compression
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression

/-- External macro compression of `s ∈ {0, …, k - 1}*` with pointer cost `c` within the bound
`B`: strings `D` and `C` over `Σ ∪ {p₁, …, p_|s|}` with
`|D| + |C| + (c - 1) · (pointer occurrences in D and C) ≤ B`, and substrings `σ p` of `D` for the
pointers, such that repeated replacement leads from `C` to `s`. -/
def Compresses (k : ℕ) (s : List ℕ) (c B : ℕ) : Prop :=
  ∃ D C : List MacroSymbol, IsOver k s.length D ∧ IsOver k s.length C ∧
    D.length + C.length + (c - 1) * (pointerCount D + pointerCount C) ≤ B ∧
    ∃ σ : ℕ → List MacroSymbol, (∀ p < s.length, σ p <:+: D) ∧
      Relation.ReflTransGen (ReplaceStep σ) C (s.map Sum.inl)

/-- `s` has an external macro compression with pointer cost `h` within the bound `B`. -/
def ExternalMacroDataCompressionFeasible (i : ExternalMacroDataCompressionInstance) : Prop :=
  Compresses i.1 i.2.1 i.2.2.1 i.2.2.2

open Classical in
/-- EXTERNAL MACRO DATA COMPRESSION as a decision problem over bitstrings. -/
noncomputable def externalMacroDataCompressionDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ExternalMacroDataCompressionInstance) x with
  | some i => decide (WellFormed i ∧ ExternalMacroDataCompressionFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.ExternalMacroDataCompression
