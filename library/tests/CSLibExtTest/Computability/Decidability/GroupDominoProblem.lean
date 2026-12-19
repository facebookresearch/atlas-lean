/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.GroupDominoProblem
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.Perm.Fin

namespace CSLibExtTest.GroupDominoProblem

open Cslib.Decidability.GroupDominoProblem
open SymbolicDynamics.GroupSubshift

private def generators : GeneratingAlphabet PUnit.{1} (Fin 1) where
  val _ := 1
  closure_eq_top := by
    ext x
    have hx : x = 1 := Subsingleton.elim _ _
    simp [hx]
  symmetric _ := ⟨0, rfl⟩

-- Both actual colors are forbidden at the sole group element.
example : dominoProblem generators (([0, 1], [[([], 0)], [([], 1)]]) : Input 1) := by
  constructor
  · simp [WellFormed]
  · rintro ⟨x, hx⟩
    have h : (x 1).val = 0 ∨ (x 1).val = 1 := by
      simpa using (x 1).property
    rcases h with h | h
    · apply hx [([], 0)] (by simp) 1
      intro z hz
      rcases List.mem_singleton.mp hz with rfl
      simp [GeneratingAlphabet.evalWord, h]
    · apply hx [([], 1)] (by simp) 1
      intro z hz
      rcases List.mem_singleton.mp hz with rfl
      simp [GeneratingAlphabet.evalWord, h]

private abbrev S3 := Equiv.Perm (Fin 3)

private def swaps : Fin 2 → S3 := fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

private def permGenerators : GeneratingAlphabet S3 (Fin 2) where
  val := swaps
  closure_eq_top := by
    rw [eq_top_iff]
    intro σ hσ
    clear hσ
    have h0 : Equiv.swap (0 : Fin 3) 1 ∈ Subgroup.closure (Set.range swaps) :=
      Subgroup.subset_closure ⟨0, by decide⟩
    have h1 : Equiv.swap (1 : Fin 3) 2 ∈ Subgroup.closure (Set.range swaps) :=
      Subgroup.subset_closure ⟨1, by decide⟩
    have h : σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 1 2 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨
        σ = Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 := by
      revert σ
      decide
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact h0
    · exact h1
    · exact mul_mem h0 h1
    · exact mul_mem h1 h0
    · exact mul_mem (mul_mem h0 h1) h0
  symmetric i := ⟨i, by revert i; decide⟩

private def colour (σ : S3) : ℕ := if σ 0 = 0 then 1 else 0

-- The chosen 3-cycle makes the left translate move 0, unlike the right or inverse translate.
example : OccursAt permGenerators [([0], 0)] colour (permGenerators.evalWord [0, 1]) := by
  unfold OccursAt
  decide

-- At the first transposition the same coding does not occur: the translated word evaluates to 1.
example : ¬ OccursAt permGenerators [([0], 0)] colour (swaps 0) := by
  unfold OccursAt
  decide

private def aliasedInput : Input 2 := ([0, 1], [[([], 0), ([0, 0], 1)]])

private theorem aliasedInput_wellFormed : WellFormed aliasedInput := by
  unfold WellFormed aliasedInput
  decide

-- The first transposition squares to 1, so the two distinct words give conflicting colors.
example : Nonempty ((toPresentation aliasedInput aliasedInput_wellFormed).toSubshift
    permGenerators).carrier := by
  apply (hasAvoidingConfiguration_iff permGenerators aliasedInput aliasedInput_wellFormed).mp
  refine ⟨fun _ => ⟨0, by simp [aliasedInput]⟩, ?_⟩
  intro c hc g
  change c ∈ [[([], 0), ([0, 0], 1)]] at hc
  rcases List.mem_singleton.mp hc with rfl
  exact not_occursAt_of_conflict permGenerators _ g
    (a := ([], 0)) (b := ([0, 0], 1)) (by simp) (by simp) (by decide) (by decide)

-- Conflicting assignments to the very same word still yield an inhabited presentation.
example : Nonempty ((toPresentation (([0, 1], [[([0], 0), ([0], 1)]]) : Input 2)
    (by unfold WellFormed; decide)).toSubshift permGenerators).carrier := by
  apply (hasAvoidingConfiguration_iff permGenerators _ _).mp
  refine ⟨fun _ => ⟨0, by simp⟩, ?_⟩
  intro c hc g
  rcases List.mem_singleton.mp hc with rfl
  exact not_occursAt_of_conflict permGenerators _ g
    (a := ([0], 0)) (b := ([0], 1)) (by simp) (by simp) rfl (by decide)

-- Invalid color data are rejected rather than classified as empty subshifts.
example : ¬ dominoProblem generators (([0], [[([], 2)]]) : Input 1) := by
  simp [dominoProblem, WellFormed]

-- A forbidden coding with no assignments occurs everywhere, unlike an empty list of codings.
example : dominoProblem generators (([0], [[]]) : Input 1) := by
  simp [dominoProblem, WellFormed, HasAvoidingConfiguration, OccursAt]

example : ¬ dominoProblem generators (([0], []) : Input 1) := by
  rintro ⟨-, h⟩
  exact h ⟨fun _ => ⟨0, by simp⟩, by simp⟩

-- An empty alphabet has no configurations, even when there are no forbidden codings.
example : dominoProblem generators (([], []) : Input 1) := by
  refine ⟨by simp [WellFormed], ?_⟩
  rintro ⟨x, -⟩
  simpa using (x 1).property

-- The decidability statement uses the ambient library's machine predicate on these inputs.
example (h : HasDecidableDominoProblem generators) :
    Cslib.Decidability.TM2Decidable (dominoProblem generators) := by
  simpa only [HasDecidableDominoProblem] using h

end CSLibExtTest.GroupDominoProblem
