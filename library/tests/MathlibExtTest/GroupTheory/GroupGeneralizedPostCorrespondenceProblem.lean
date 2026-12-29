/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceProblem

/-!
# Tests for `generalizedPostCorrespondenceProblem`

Membership unfolds to a solution word of the evaluated instance. An instance whose words are all
empty is a yes-instance for every generating family. In the free group on one generator `x`, the
instance with `a₁ = x` and all other words empty is a no-instance, and the instance with the pair
`(x, 1)` and `a₂ = x` is a yes-instance whose only solution is the letter `x₁`, so the empty word
does not solve it.
-/

namespace MathlibExtTest.GroupTheory.GroupGeneralizedPostCorrespondenceProblem

open MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceProblem
open MathlibExt.GroupTheory.GroupGeneralizedPostCorrespondenceWanted
open MathlibExt.GroupTheory.WordProblemSolvableShared (Word)

/-- Membership is GPCP for the underlying family. -/
example {G : Type*} [Group G] {k : ℕ}
    (A : {A : Fin k → G // Subgroup.closure (Set.range A) = ⊤}) (i : Instance k) :
    i ∈ generalizedPostCorrespondenceProblem A ↔ gpcp A.1 i :=
  Iff.rfl

/-- Membership asks for a word on `pairCount i` letters solving the evaluated instance. -/
example {G : Type*} [Group G] {k : ℕ}
    (A : {A : Fin k → G // Subgroup.closure (Set.range A) = ⊤}) (i : Instance k) :
    i ∈ generalizedPostCorrespondenceProblem A ↔
      ∃ w : FreeGroup (Fin (pairCount i)),
        FreeGroup.lift A.1 (FreeGroup.mk i.leftPrefix) *
            FreeGroup.lift (fun j => FreeGroup.lift A.1 (FreeGroup.mk ((i.first :: i.rest)[j].1)))
              w * FreeGroup.lift A.1 (FreeGroup.mk i.leftSuffix) =
          FreeGroup.lift A.1 (FreeGroup.mk i.rightPrefix) *
            FreeGroup.lift (fun j => FreeGroup.lift A.1 (FreeGroup.mk ((i.first :: i.rest)[j].2)))
              w * FreeGroup.lift A.1 (FreeGroup.mk i.rightSuffix) :=
  Iff.rfl

/-- An instance whose words are all empty is a yes-instance, solved by the empty word. -/
example {G : Type*} [Group G] {k : ℕ}
    (A : {A : Fin k → G // Subgroup.closure (Set.range A) = ⊤}) (rest : List (Word k × Word k)) :
    (⟨([], []), rest.map fun _ => ([], []), [], [], [], []⟩ : Instance k) ∈
      generalizedPostCorrespondenceProblem A :=
  ⟨1, by simp [GroupGeneralizedPostCorrespondence.IsSolution]⟩

/-- The generator family of the free group on one generator. -/
abbrev oneGenerator : {A : Fin 1 → FreeGroup (Fin 1) // Subgroup.closure (Set.range A) = ⊤} :=
  ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩

/-- In the free group on `x`, the equation `x w(1) = w(1)` has no solution. -/
example : (⟨([], []), [], [(0, true)], [], [], []⟩ : Instance 1) ∉
    generalizedPostCorrespondenceProblem oneGenerator := by
  rintro ⟨w, hw⟩
  simp [GroupGeneralizedPostCorrespondence.IsSolution] at hw

/-- In the free group on `x`, the equation `w(x) = x w(1)` is solved by `w = x₁`. -/
example : (⟨([(0, true)], []), [], [], [], [(0, true)], []⟩ : Instance 1) ∈
    generalizedPostCorrespondenceProblem oneGenerator :=
  ⟨FreeGroup.of 0, by simp [GroupGeneralizedPostCorrespondence.IsSolution]⟩

/-- The empty word does not solve the previous instance. -/
example : ¬ GroupGeneralizedPostCorrespondence.IsSolution (n := 0)
    (fun _ => FreeGroup.of (0 : Fin 1)) (fun _ => 1) 1 1 (FreeGroup.of 0) 1 1 := by
  simp only [GroupGeneralizedPostCorrespondence.IsSolution, map_one, mul_one]
  exact fun h => FreeGroup.of_ne_one _ h.symm

end MathlibExtTest.GroupTheory.GroupGeneralizedPostCorrespondenceProblem
