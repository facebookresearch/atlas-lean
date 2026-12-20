/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.ThreeByThree
import Mathlib.Tactic

/-!
**A late offer and an unstable alternative.**
In the A-proposing run, participant one reaches B zero before B two. In the reversed run,
B two is turned down twice. Under the unchanged preferences the identity assignment has a
blocking pair: A two and B zero both want the change.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.1, pp. 188–189, supplies the fixed lists;
the intermediate offers and this alternative-assignment check are derived here. -/

namespace MathlibExtTest.GameTheory.Matching.ThreeByThree

open MathlibExt.GameTheory.Matching.ThreeByThree MathlibExt.GameTheory.Matching.RuralHospitals

example : (1, 0) ∈ offersAfter true 4 ∧ (1, 2) ∉ offersAfter true 4 ∧
    (1, 2) ∈ offersAfter true 5 := by decide

example : (2, 2) ∈ offersAfter false 1 ∧ (2, 0) ∉ offersAfter false 1 ∧
    (2, 0) ∈ offersAfter false 2 ∧ (2, 1) ∉ offersAfter false 2 ∧
    (2, 1) ∈ offersAfter false 3 := by
  decide

example : ¬ IsStableSingle (prefs true) (prefs false) (Equiv.refl (Fin 3)).toPEquiv := by
  intro h; apply h.2.2 2 0
  change rank true 2 0 < rank true 2 2 ∧ rank false 0 2 < rank false 0 0
  decide

example : proposalMatching (prefs true) (prefs false) 1 = some 2 ∧
    proposalMatching (prefs false) (prefs true) 1 = some 0 := by
  rw [both_outputs.1, both_outputs.2]; decide

end MathlibExtTest.GameTheory.Matching.ThreeByThree
