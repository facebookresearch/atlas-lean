/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.BoundedWitness

/-! # Short CNF certificates: execution, empty-word convention, and sharpness -/

open Cslib.Language

namespace CSLibExtTest.BoundedWitness

-- The final rule has to use the same already-certified child twice, in the next round.
private def ladder : List (ContextFreeRule ℕ ℕ) :=
  [⟨2, [.nonterminal 1, .nonterminal 1]⟩, ⟨1, [.nonterminal 0, .nonterminal 0]⟩,
    ⟨0, [.terminal 7]⟩]

example : cnfWitness? ladder 2 2 = none := by decide
example : cnfWitness? ladder 3 2 = some [7, 7, 7, 7] := by decide

-- An unseeded binary cycle cannot supply a certificate.
example : cnfWitness? ([⟨0, [.nonterminal 0, .nonterminal 0]⟩] : List (ContextFreeRule Bool ℕ))
    3 0 = none := by decide

private abbrev epsilonRules : List (ContextFreeRule Empty Unit) := [⟨(), []⟩]

private abbrev epsilonCFG : ContextFreeGrammar Empty := ⟨Unit, (), epsilonRules.toFinset⟩

example : cnfWitness? epsilonRules 0 () = none ∧ cnfWitness? epsilonRules 1 () = some [] := by
  decide

example : ∃ w, cnfWitness? epsilonRules 1 () = some w ∧ w ∈ epsilonCFG.language ∧
    w.length ≤ 1 := by
  have hcnf : IsChomskyNormalForm epsilonCFG := by
    constructor
    · intro r hr
      obtain rfl : r = ⟨(), []⟩ := by simpa [epsilonCFG, epsilonRules] using hr
      exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · left
      intro r hr
      obtain rfl : r = ⟨(), []⟩ := by simpa [epsilonCFG, epsilonRules] using hr
      simp
  have he : [] ∈ epsilonCFG.language := mem_language_iff_yields.mpr
    (yields_of_rule (g := epsilonCFG) (r := ⟨(), []⟩) (by decide) Yields.nil)
  exact hcnf.cnfWitness_spec (R := epsilonRules) (by intro r; simp [epsilonCFG]) ⟨[], he⟩

-- At k = 0 the exponent is zero but the sole generated word has length one, not zero.
example : (doublingCNF 0).language = {List.replicate 1 ()} := (doublingCNF_exact 0).2.2

example (k : ℕ) {w : List Unit} (h : w ∈ (doublingCNF k).language) : w.length = 2 ^ k := by
  rw [(doublingCNF_exact k).2.2] at h
  obtain rfl : w = List.replicate (2 ^ k) () := h
  exact List.length_replicate

end CSLibExtTest.BoundedWitness
