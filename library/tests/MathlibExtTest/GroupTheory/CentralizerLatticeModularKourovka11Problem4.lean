/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerLatticeModularKourovka11Problem4
import Mathlib.Tactic

/-!
# Regression tests for the centralizer sublattice counterexample
-/

namespace MathlibExt.GroupTheory.CentralizerLatticeModularKourovka11Problem4Wanted

-- The empty subset witnesses the whole group.
example {G : Type} [Group G] : IsCentralizer (⊤ : Subgroup G) :=
  ⟨∅, (Subgroup.centralizer_eq_top_iff_subset.mpr (Set.empty_subset _)).symm⟩

-- Extract a genuine failure, with the join closure hypothesis still in force.
example : ∃ (G : Type) (_ : Group G),
    (∀ A B : Subgroup G, IsCentralizer A → IsCentralizer B → IsCentralizer (A ⊔ B)) ∧
    ∃ A B C : Subgroup G, IsCentralizer A ∧ IsCentralizer B ∧ IsCentralizer C ∧
      A ≤ C ∧ (A ⊔ B) ⊓ C ≠ A ⊔ (B ⊓ C) := by
  have h := centralizerSublatticeModular_refuted
  unfold centralizerSublatticeModular at h
  push Not at h
  exact h

end MathlibExt.GroupTheory.CentralizerLatticeModularKourovka11Problem4Wanted
