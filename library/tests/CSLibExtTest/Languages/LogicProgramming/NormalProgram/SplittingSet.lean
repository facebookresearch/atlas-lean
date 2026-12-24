/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.SplittingSet

/-!
# Tests for the residual top of a normal program
-/

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.SplittingSet

open Cslib.LogicProgramming Cslib.LogicProgramming.NormalProgram

-- The bottom fact disappears. Of the three top rules, one survives with both signs
-- of outside atoms intact, one needs the false atom 1 and one negates the true atom 0.
example : residualTop ({⟨0, ∅, ∅⟩, ⟨2, {0, 3}, {1, 4}⟩, ⟨5, {1}, ∅⟩, ⟨6, ∅, {0}⟩} :
    NormalProgram ℕ) {0, 1} {0} = {⟨2, {3}, {4}⟩} := by
  simp [residualTop, Finset.filter_insert, Finset.filter_singleton]

-- Different original rules can become the same fact.
example : residualTop ({⟨2, {0}, ∅⟩, ⟨2, ∅, {1}⟩} : NormalProgram ℕ) {0, 1} {0} =
    {⟨2, ∅, ∅⟩} := by
  simp [residualTop, Finset.filter_insert, Finset.filter_singleton]

-- With no atoms in the bottom, even a rule with both signs of the same atom is retained.
example {α : Type*} (P : NormalProgram α) : P.residualTop ∅ ∅ = P := by
  ext r
  simp [mem_residualTop]

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.SplittingSet
