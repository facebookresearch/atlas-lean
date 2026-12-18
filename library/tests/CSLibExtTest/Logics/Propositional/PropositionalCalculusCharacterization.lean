/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Propositional.PropositionalCalculusCharacterization

/-! Tests for the characterization of propositional calculi: its least-closure clause with the
theorem set of a second calculus recovers comparison by deriving axioms, its preorder clause gives
reflexivity, and its recognizing clauses read the problems as comparisons. -/

namespace PropositionalCalculusCharacterizationTest

open FirstOrder Cslib.Logic Cslib.Logic.PropositionalCalculus
  Cslib.Logic.PropositionalCalculusWanted

variable (L : Language) [Finite (Σ n : ℕ, L.Functions n)] (imp : L.Functions 2)

-- The least-closure clause, applied to the theorem set of `Q`.
example (P Q : PropositionalCalculus imp) (h : ∀ A ∈ P.axioms, Q.Derives A) : P ≤ Q := by
  obtain ⟨hP, -⟩ := propositionalCalculus_characterization L imp
  obtain ⟨-, -, -, -, -, hleast⟩ := hP P
  obtain ⟨-, -, -, hmp, hsub, -⟩ := hP Q
  exact ((propositionalCalculus_characterization L imp).2.1 P Q).2
    (hleast Q.theoremSet h (fun A B hA hAB => hmp A B hA hAB) (fun A σ hA => hsub A σ hA))

example (P : PropositionalCalculus imp) : P ≤ P :=
  ((propositionalCalculus_characterization L imp).2.1 P P).2 subset_rfl

example (P₀ P : PropositionalCalculus imp) (h : P.theoremSet = P₀.theoremSet) :
    RecognizesAxiomatizations P₀ P :=
  ((propositionalCalculus_characterization L imp).2.2.2.1 P₀ P).2.2.2 h

example (P₀ : PropositionalCalculus imp) : RecognizesCompleteness P₀ ⟨P₀, le_rfl⟩ :=
  ((propositionalCalculus_characterization L imp).2.2.2.2 P₀ ⟨P₀, le_rfl⟩).2 le_rfl

end PropositionalCalculusCharacterizationTest
