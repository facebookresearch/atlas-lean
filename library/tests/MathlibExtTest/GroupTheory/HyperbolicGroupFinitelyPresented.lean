/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupHyperbolic
import MathlibExt.GroupTheory.HyperbolicGroupFinitelyPresented

namespace MathlibExtTest.GroupTheory.HyperbolicGroupFinitelyPresented

open MathlibExt.GroupTheory.HyperbolicGroupWanted

-- The empty generating family is allowed.
example {G : Type*} [Group G] [Subsingleton G] : Group.IsFinitelyPresented G :=
  isFinitelyPresented_of_isHyperbolic (Group.IsHyperbolic.of_subsingleton G)

-- Apply the theorem to an infinite nonabelian group with hyperbolicity constant zero.
example : Group.IsFinitelyPresented (FreeGroup (Fin 2)) :=
  isFinitelyPresented_of_isHyperbolic
    ⟨Fin 2, inferInstance, ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩, 0,
      freeGroup_isDeltaHyperbolic_zero (Fin 2)⟩

-- A redundant generating family: the last two generators are the same. A decider
-- must accept their quotient but reject the commutator of the two free generators.
example : ∃ d : List (Fin 3 × Bool) → Bool, Computable d ∧
    d [(1, true), (2, false)] = true ∧
    d [(0, true), (1, true), (0, false), (1, false)] = false := by
  let f (i : Fin 3) : FreeGroup (Fin 2) := FreeGroup.of (if i = 0 then 0 else 1)
  have hgen : Subgroup.closure (Set.range f) = ⊤ := by
    apply top_unique
    rw [← FreeGroup.closure_range_of (Fin 2)]
    apply Subgroup.closure_mono
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  let P : Group.Generators (FreeGroup (Fin 2)) (Fin 3) := ⟨f, hgen⟩
  have hyp : Group.IsHyperbolic (FreeGroup (Fin 2)) :=
    ⟨Fin 2, inferInstance, ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩, 0,
      freeGroup_isDeltaHyperbolic_zero _⟩
  obtain ⟨d, hd, he⟩ := ComputablePred.computable_iff.mp (wordProblemSolvable_of_isHyperbolic hyp P)
  refine ⟨d, hd, ?_, ?_⟩
  · have h : P.lift (FreeGroup.mk [(1, true), (2, false)]) = 1 := by
      change FreeGroup.lift f (FreeGroup.mk _) = 1
      dsimp [f]
      decide
    exact Eq.mp (congrFun he _) h
  · have h : P.lift (FreeGroup.mk [(0, true), (1, true), (0, false), (1, false)]) ≠ 1 := by
      change FreeGroup.lift f (FreeGroup.mk _) ≠ 1
      dsimp [f]
      decide
    apply Bool.eq_false_iff.mpr
    exact fun htrue => h (Eq.mpr (congrFun he _) htrue)

-- The quantification over finite alphabets includes the empty one.
example {G : Type*} [Group G] [Subsingleton G] (P : Group.Generators G (Fin 0)) :
    MathlibExt.GroupTheory.WordProblemSolvableShared.WordProblemSolvable P.lift :=
  wordProblemSolvable_of_isHyperbolic (Group.IsHyperbolic.of_subsingleton G) P

end MathlibExtTest.GroupTheory.HyperbolicGroupFinitelyPresented
