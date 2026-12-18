/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logic.AssociativeNormalModalLogicEffectiveEquivalence

/-!
# Tests for the effective translations of associative modal logic
-/

namespace CSLibExtTest.Logic.AssociativeNormalModalLogicEffectiveEquivalence

open AssociativeModalLogic AssociativeModalLogic.Wanted
open Cslib.Logic.Modal (Proposition)

-- The diamond tag distinguishes the binary modality from disjunction with the same inputs.
example (φ ψ : Formula ℕ) :
    formulaCode (binaryDiamond φ ψ) ≠ formulaCode (.or φ ψ) := by
  simp [binaryDiamond, formulaCode, Nat.pair_eq_pair]

-- The first atom has code 0, top has code 8, and the equation between the first two atoms
-- has code 1. In the reverse translation the atoms must occur in the given order.
example : ∃ f g : ℕ → ℕ, Computable f ∧ Computable g ∧
    f 0 = 64 ∧ g 1 = formulaCode (Proposition.iff (.atom 0) (.atom 1)) := by
  obtain ⟨f, g, hf, hg, hf', hg', _, _⟩ :=
    effectiveEquivalence_of_isAssociativeNormal _ ak2_isLeast.1
  exact ⟨f, g, hf, hg, hf' (.atom 0), hg' (.atom 0, .atom 1)⟩

-- Translate the associativity axiom to an equation, then read the equation back in the logic.
example (L : Set (Formula ℕ)) (hL : IsAssociativeNormal L) :
    Proposition.iff associativityAxiom (.not .false) ∈ L := by
  obtain ⟨_, _, _, _, _, _, hFormula, hEquation⟩ :=
    effectiveEquivalence_of_isAssociativeNormal L hL
  exact (hEquation (formulaToEquation associativityAxiom)).mp ((hFormula _).mp hL.2)

end CSLibExtTest.Logic.AssociativeNormalModalLogicEffectiveEquivalence
