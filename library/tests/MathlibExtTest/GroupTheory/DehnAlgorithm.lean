/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.GroupTheory.DehnAlgorithm

/-! # Tests for Dehn's algorithm -/

open MetaMathlibExt

-- The rules `a ↦ 1` and `a⁻¹ ↦ 1` on one letter `a`: every nonempty word starts with a left side.
private theorem kill_isDehn :
    IsDehnPresentation (fun b : Bool => [((0 : Fin 1), b)]) (fun _ => []) := by
  refine ⟨⟨true⟩, fun _ => by simp, fun w hw _ => ?_⟩
  obtain ⟨⟨s, b⟩, t, rfl⟩ := List.exists_cons_of_ne_nil hw
  exact ⟨b, [], t, by simp [Fin.fin_one_eq_zero s]⟩

-- The presented group is trivial, and its word problem on the one letter is solvable.
example : MathlibExt.GroupTheory.WordProblemSolvableShared.WordProblemSolvable
    ((PresentedGroup.mk
      (Set.range fun b : Bool => FreeGroup.mk [((0 : Fin 1), b)] * (FreeGroup.mk [])⁻¹)).comp
      (FreeGroup.map (Equiv.refl (Fin 1)))) :=
  kill_isDehn.dehn_algorithm.2.2.2 1 (Equiv.refl _)

-- Two replacement steps in a row need a word of at least two letters.
example (w₁ w₂ w₃ : List (Fin 1 × Bool))
    (h : [w₁, w₂, w₃].IsChain
      (fun x y => ∃ (b : Bool) (l r : List (Fin 1 × Bool)), x = l ++ [(0, b)] ++ r ∧
        y = l ++ [] ++ r)) :
    2 ≤ w₁.length := by
  have := kill_isDehn.dehn_algorithm.1 w₁ [w₂, w₃] h
  simp only [List.length_cons, List.length_nil] at this
  omega

-- The run with these two rules empties a word of three letters.
example : rewriteRun [([((0 : Fin 1), true)], []), ([(0, false)], [])]
    [(0, true), (0, false), (0, true)] = [] := by decide

-- With the single rule `a a ↦ a`, the run stops at a word on which the rule no longer applies.
example : rewriteRun [([((0 : Fin 1), true), (0, true)], [(0, true)])]
    [(0, true), (0, true), (0, true), (0, false)] = [(0, true), (0, false)] := by decide
