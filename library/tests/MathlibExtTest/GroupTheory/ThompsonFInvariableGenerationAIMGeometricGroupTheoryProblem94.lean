/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThompsonFInvariableGenerationAIMGeometricGroupTheoryProblem94
import MathlibExt.GroupTheory.SpecificGroups.ThompsonGroupF

/-!
# Conjugacy classes and proper subgroups of Thompson's group

Every proper subgroup misses a conjugacy class.
-/

namespace MathlibExtTest.GroupTheory.ThompsonFInvariableGenerationAIMGeometricGroupTheoryProblem94

open CannonFloydParry
open MathlibExt.GroupTheory.ThompsonFInvariableGenerationAIMGeometricGroupTheoryProblem94Wanted
open MathlibExt.GroupTheory.ThompsonGroupHowsonKourovka19Problem40Wanted

example (H : Subgroup ThompsonGroupF) (hH : H ≠ ⊤) :
    ∃ x : ThompsonGroupF, ∀ g : ThompsonGroupF, g⁻¹ * x * g ∉ H := by
  classical
  let invariant (rels : Set (FreeGroup (Fin 2))) :=
    ∃ (n : ℕ) (x : Fin n → PresentedGroup rels), ∀ g : Fin n → PresentedGroup rels,
      Subgroup.closure (Set.range fun i => (g i)⁻¹ * x i * g i) = ⊤
  have h : invariant thompsonRelators := by
    refine (congrArg invariant ?_).mp thompsonFFinitelyInvariablyGenerated_holds
    simp [thompsonRelators, pow_two, mul_assoc]
  obtain ⟨n, x, hx⟩ := h
  by_contra! hall
  choose g hg using fun i => hall (x i)
  apply hH
  apply eq_top_iff.mpr
  rw [← hx g, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact hg i

end MathlibExtTest.GroupTheory.ThompsonFInvariableGenerationAIMGeometricGroupTheoryProblem94
