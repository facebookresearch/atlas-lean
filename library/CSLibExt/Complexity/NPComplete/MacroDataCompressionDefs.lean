/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Logic.Relation

/-!
# Macro data compression

The shared symbols and substitution rule of external and internal macro compression,
internal feasibility, and the decision problem with fixed pointer cost.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete

namespace ExternalMacroDataCompression

/-- An instance: the alphabet size `k` (`Σ = {0, …, k - 1}`), the string `s`, the pointer cost
`h`, and the bound `B`. -/
abbrev ExternalMacroDataCompressionInstance := ℕ × List ℕ × ℕ × ℕ

/-- A symbol of `Σ ∪ {pᵢ}`: a letter `Sum.inl a` or a pointer `Sum.inr j`. -/
abbrev MacroSymbol := ℕ ⊕ ℕ

/-- `u` is a string over `{0, …, k - 1} ∪ {p₁, …, p_m}`: its letters are below `k` and its
pointer indices below `m`. -/
def IsOver (k m : ℕ) (u : List MacroSymbol) : Prop :=
  ∀ c ∈ u, Sum.elim (· < k) (· < m) c

/-- The number of occurrences of pointers in `u`. -/
def pointerCount (u : List MacroSymbol) : ℕ := u.countP Sum.isRight

/-- One replacement step: an occurrence of a pointer `p` in `u` is replaced by the string
`σ p`. -/
def ReplaceStep (σ : ℕ → List MacroSymbol) (u v : List MacroSymbol) : Prop :=
  ∃ x y : List MacroSymbol, ∃ p : ℕ, u = x ++ Sum.inr p :: y ∧ v = x ++ σ p ++ y

/-- Well-formedness of an instance: `s` is a string over `{0, …, k - 1}`, and `h` and `B` are
positive. -/
def WellFormed (i : ExternalMacroDataCompressionInstance) : Prop :=
  (∀ a ∈ i.2.1, a < i.1) ∧ 0 < i.2.2.1 ∧ 0 < i.2.2.2

end ExternalMacroDataCompression

namespace InternalMacroDataCompression

open ExternalMacroDataCompression

/-- Some string `C` over `Σ ∪ {p₁, …, p_|s|}` with `|C| + (h - 1) · (pointer occurrences in C)
≤ B`, and substrings `σ p` of `C` for the pointers, such that repeated replacement leads from `C`
to `s`. -/
def InternalMacroDataCompressionFeasible (i : ExternalMacroDataCompressionInstance) : Prop :=
  ∃ C : List MacroSymbol, IsOver i.1 i.2.1.length C ∧
    C.length + (i.2.2.1 - 1) * pointerCount C ≤ i.2.2.2 ∧
    ∃ σ : ℕ → List MacroSymbol, (∀ p < i.2.1.length, σ p <:+: C) ∧
      Relation.ReflTransGen (ReplaceStep σ) C (i.2.1.map Sum.inl)

end InternalMacroDataCompression

namespace InternalMacroDataCompressionFixedPointerCost

/-- An instance: the alphabet size `k` (`Σ = {0, …, k - 1}`), the string `s`, and the bound
`B`; the pointer cost `h` is fixed. -/
abbrev InternalMacroDataCompressionFixedPointerCostInstance := ℕ × List ℕ × ℕ

/-- The [SR23] instance `(k, s, h, B)` of an instance `(k, s, B)` and the fixed pointer cost
`h`. -/
abbrev withCost (h : ℕ) (i : InternalMacroDataCompressionFixedPointerCostInstance) :
    ExternalMacroDataCompression.ExternalMacroDataCompressionInstance :=
  (i.1, i.2.1, h, i.2.2)

open Classical in
/-- INTERNAL MACRO DATA COMPRESSION for a fixed pointer cost `h` as a decision problem over
bitstrings. -/
noncomputable def internalMacroDataCompressionFixedPointerCostDec (h : ℕ) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := InternalMacroDataCompressionFixedPointerCostInstance) x with
  | some i => decide (ExternalMacroDataCompression.WellFormed (withCost h i) ∧
      InternalMacroDataCompression.InternalMacroDataCompressionFeasible (withCost h i))
  | none => false

end InternalMacroDataCompressionFixedPointerCost

end MetaMathlibExt.Complexity.NPComplete
