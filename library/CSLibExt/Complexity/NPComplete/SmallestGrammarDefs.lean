/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Computability.ContextFreeGrammar

/-!
# SMALLEST GRAMMAR

This module defines grammar size, feasibility and the decision problem on bitstrings.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.SmallestGrammar

/-- An instance: the string `w` and the bound `K`. -/
abbrev SmallestGrammarInstance := List ℕ × ℕ

/-- The size of a grammar: the total number of symbols on the right sides of all its rules. -/
@[expose]
def grammarSize (g : ContextFreeGrammar ℕ) : ℕ :=
  ∑ r ∈ g.rules, r.output.length

/-- Some context-free grammar of size at most `K` generates exactly the string `w`. -/
@[expose]
def SmallestGrammarFeasible (i : SmallestGrammarInstance) : Prop :=
  ∃ g : ContextFreeGrammar ℕ, g.language = {i.1} ∧ grammarSize g ≤ i.2

open Classical in
/-- SMALLEST GRAMMAR as a decision problem over bitstrings. -/
@[expose]
noncomputable def smallestGrammarDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := SmallestGrammarInstance) x with
  | some i => decide (SmallestGrammarFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.SmallestGrammar
