/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.GroupTheory.FinitelyPresentedOrderableWordProblem

namespace MathlibExt.GroupTheory.FinitelyPresentedOrderableWordProblemKourovka17Problem29Wanted

example : finitelyPresentedOrderableInsolubleWordProblem :=
  finitelyPresentedOrderableInsolubleWordProblem_holds

-- Check both translations, surjectivity of the selected marking, and the
-- predicate on signed words for that same marking.
example : ∃ (G : Type) (_ : Group G), Group.IsFinitelyPresented G ∧
    (∃ r : G → G → Prop, IsLinearOrder G r ∧ ∀ a b c, r a b →
      r (c * a) (c * b) ∧ r (a * c) (b * c)) ∧
    ∃ (k : ℕ) (g : Fin k → G), Function.Surjective (FreeGroup.lift g) ∧
      ¬ ComputablePred (fun w : List (Fin k × Bool) => FreeGroup.lift g (FreeGroup.mk w) = 1) := by
  obtain ⟨G, inst, fp, ⟨r, hr⟩, k, g, hg, h⟩ := finitelyPresentedOrderableInsolubleWordProblem_holds
  exact ⟨G, inst, fp, ⟨r, hr⟩, k, g, FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hg, h⟩

end MathlibExt.GroupTheory.FinitelyPresentedOrderableWordProblemKourovka17Problem29Wanted
