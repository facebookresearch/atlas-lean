/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalProgram.ClarkCompletionModels

/-!
# Tests for models of the Clark completion

Exercises `Cslib.LogicProgramming.NormalProgram.isModel_clarkCompletion_iff_isSupportedModel` on
concrete programs and edge cases:

- Lifschitz's example (49) (`p ← not q`, `q ← not r`): `{q}` is both a completion model and a
  supported model, while `{p, r}` is a model of the program but neither.
- The self-loop `true ← true` over `Bool`: `∅` and `{true}` satisfy the completion, while
  `{false}` and `{true, false}` do not.
- The empty program over a proper subset `{false}` of `Bool`: `{true}` satisfies every formula in
  the completion over `{false}` yet is not supported, demonstrating that the containment `I ⊆ A`
  is essential when `A` does not cover the full atom type.
- The empty program over `A = ∅`, and extra ambient atoms outside `P.atoms` (`{0 ← }` over
  `{0, 1}`).
-/

namespace CSLibExtTest.Languages.LogicProgramming.NormalProgram.ClarkCompletionModels

open Cslib.LogicProgramming
open Cslib.LogicProgramming.NormalProgram
open WantedExt.Logic.ClarkCompletionWanted
open MathlibExt.Logic.SupportedModelsWanted

/-- In Lifschitz's example (49) (`0 ← not 1`, `1 ← not 2` over `{0, 1, 2}`), `{1}` satisfies the
Clark completion and is therefore a supported model. -/
example :
    let P : NormalProgram ℕ := {⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}
    let A : Finset ℕ := {0, 1, 2}
    have hPA : @NormalProgram.atoms ℕ (Classical.decEq ℕ) P ⊆ A := by
      intro a ha
      rw [@NormalProgram.mem_atoms _ (Classical.decEq _)] at ha
      rcases ha with ⟨r, hr, h⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [A] at h ⊢ <;> omega
    ({1} : Set ℕ) ⊆ (A : Set ℕ) ∧
      (∀ φ ∈ (clark_completion P A hPA).1, φ ({1} : Set ℕ)) ∧
      IsSupportedModel P ({1} : Set ℕ) := by
  intro P A hPA
  have hsupp : IsSupportedModel P ({1} : Set ℕ) := by
    refine ⟨?_, ?_⟩
    · intro r hr hbody
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exfalso
        exact hbody.2 1 (by simp) (Set.mem_singleton 1)
      · exact Set.mem_singleton 1
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      refine ⟨⟨1, ∅, {2}⟩, by simp [P], rfl, ?_⟩
      simp [GroundRule.BodyHolds]
  have hcomp := (isModel_clarkCompletion_iff_isSupportedModel P A hPA ({1} : Set ℕ)).mpr hsupp
  exact ⟨hcomp.1, hcomp.2, hsupp⟩

/-- In Lifschitz's example (49), `{0, 2}` is a model of `P` contained in `A`, yet fails the
completion formula for `2` and is not a supported model. -/
example :
    let P : NormalProgram ℕ := {⟨0, ∅, {1}⟩, ⟨1, ∅, {2}⟩}
    let A : Finset ℕ := {0, 1, 2}
    have hPA : @NormalProgram.atoms ℕ (Classical.decEq ℕ) P ⊆ A := by
      intro a ha
      rw [@NormalProgram.mem_atoms _ (Classical.decEq _)] at ha
      rcases ha with ⟨r, hr, h⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp [A] at h ⊢ <;> omega
    P.IsModel ({0, 2} : Set ℕ) ∧
      ¬(∀ φ ∈ (clark_completion P A hPA).1, φ ({0, 2} : Set ℕ)) ∧
      ¬IsSupportedModel P ({0, 2} : Set ℕ) := by
  intro P A hPA
  have hmod : P.IsModel ({0, 2} : Set ℕ) := by
    intro r hr _
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · simp
    · exfalso
      rename_i hbody
      exact hbody.2 2 (by simp) (by simp)
  have hnot_supp : ¬IsSupportedModel P ({0, 2} : Set ℕ) := by
    intro hsupp
    obtain ⟨r, hr, hhead, _⟩ := hsupp.2 2 (by simp)
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp at hhead
  have hsub : ({0, 2} : Set ℕ) ⊆ (A : Set ℕ) := by
    intro a ha
    simp [A] at ha ⊢
    rcases ha with rfl | rfl <;> omega
  have hnot_comp : ¬(∀ φ ∈ (clark_completion P A hPA).1, φ ({0, 2} : Set ℕ)) := by
    intro hsat
    exact hnot_supp
      ((isModel_clarkCompletion_iff_isSupportedModel P A hPA ({0, 2} : Set ℕ)).mp ⟨hsub, hsat⟩)
  exact ⟨hmod, hnot_comp, hnot_supp⟩

/-- For the self-loop `true ← true` over `A = {true, false}`, `∅` and `{true}` satisfy the
completion while `{false}` and `{true, false}` do not. -/
example :
    let P : NormalProgram Bool := {⟨true, {true}, ∅⟩}
    let A : Finset Bool := Finset.univ
    have hPA : @NormalProgram.atoms Bool (Classical.decEq Bool) P ⊆ A := Finset.subset_univ _
    (∀ φ ∈ (clark_completion P A hPA).1, φ (∅ : Set Bool)) ∧
      (∀ φ ∈ (clark_completion P A hPA).1, φ ({true} : Set Bool)) ∧
      ¬(∀ φ ∈ (clark_completion P A hPA).1, φ ({false} : Set Bool)) ∧
      ¬(∀ φ ∈ (clark_completion P A hPA).1, φ ({true, false} : Set Bool)) := by
  intro P A hPA
  have h0 : IsSupportedModel P (∅ : Set Bool) := by
    refine ⟨?_, fun _ h => False.elim h⟩
    intro r hr hbody
    simp only [P, Finset.mem_singleton] at hr
    subst hr
    exact hbody.1 true (by simp)
  have h1 : IsSupportedModel P ({true} : Set Bool) := by
    refine ⟨?_, ?_⟩
    · intro r hr _
      simp only [P, Finset.mem_singleton] at hr
      subst hr
      exact Set.mem_singleton true
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      refine ⟨⟨true, {true}, ∅⟩, by simp [P], rfl, ?_⟩
      simp [GroundRule.BodyHolds]
  have hnotF : ¬IsSupportedModel P ({false} : Set Bool) := by
    intro h
    obtain ⟨r, hr, hhead, _⟩ := h.2 false (by simp)
    simp only [P, Finset.mem_singleton] at hr
    subst hr
    simp at hhead
  have hnot2 : ¬IsSupportedModel P ({true, false} : Set Bool) := by
    intro h
    obtain ⟨r, hr, hhead, _⟩ := h.2 false (by simp)
    simp only [P, Finset.mem_singleton] at hr
    subst hr
    simp at hhead
  refine ⟨((isModel_clarkCompletion_iff_isSupportedModel P A hPA ∅).mpr h0).2,
    ((isModel_clarkCompletion_iff_isSupportedModel P A hPA {true}).mpr h1).2, ?_, ?_⟩
  · intro hsat
    exact hnotF ((isModel_clarkCompletion_iff_isSupportedModel P A hPA {false}).mp
      ⟨by intro a _; simp [A], hsat⟩)
  · intro hsat
    exact hnot2 ((isModel_clarkCompletion_iff_isSupportedModel P A hPA {true, false}).mp
      ⟨by intro a _; simp [A], hsat⟩)

/-- Boundary witness for the containment `I ⊆ A`: for `P = ∅` over `A = {false} ⊂ Bool`,
`I = {true}` satisfies every formula in `(clark_completion P A hPA).1`, yet is not a supported
model of `P` because `true ∉ A`. -/
example :
    let P : NormalProgram Bool := ∅
    let A : Finset Bool := {false}
    have hPA : @NormalProgram.atoms Bool (Classical.decEq Bool) P ⊆ A := by
      intro a ha
      rw [@NormalProgram.mem_atoms _ (Classical.decEq _)] at ha
      rcases ha with ⟨r, hr, _⟩
      exact absurd hr (Finset.notMem_empty r)
    (∀ φ ∈ (clark_completion P A hPA).1, φ ({true} : Set Bool)) ∧
      ¬(({true} : Set Bool) ⊆ (A : Set Bool)) ∧
      ¬IsSupportedModel P ({true} : Set Bool) := by
  intro P A hPA
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ
    obtain ⟨a, ha, rfl⟩ := (clark_completion P A hPA).2 φ |>.mp hφ
    simp only [A, Finset.mem_singleton] at ha
    subst ha
    simp [P]
  · intro hsub
    have hf : true ∈ (A : Set Bool) := hsub (Set.mem_singleton true)
    simp [A] at hf
  · intro hsupp
    obtain ⟨r, hr, _, _⟩ := hsupp.2 true (Set.mem_singleton true)
    exact Finset.notMem_empty r hr

/-- Empty program over `A = ∅`: `∅` is the unique supported model and completion model. -/
example :
    let P : NormalProgram ℕ := ∅
    let A : Finset ℕ := ∅
    have hPA : @NormalProgram.atoms ℕ (Classical.decEq ℕ) P ⊆ A := by
      intro a ha
      rw [@NormalProgram.mem_atoms _ (Classical.decEq _)] at ha
      rcases ha with ⟨r, hr, _⟩
      exact absurd hr (Finset.notMem_empty r)
    ∀ I : Set ℕ, (I ⊆ (A : Set ℕ) ∧ ∀ φ ∈ (clark_completion P A hPA).1, φ I) ↔ I = ∅ := by
  intro P A hPA I
  rw [isModel_clarkCompletion_iff_isSupportedModel P A hPA I]
  constructor
  · intro h
    ext a
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ha
    obtain ⟨r, hr, _, _⟩ := h.2 a ha
    exact Finset.notMem_empty r hr
  · rintro rfl
    exact ⟨fun r hr => absurd hr (Finset.notMem_empty r), fun _ h => False.elim h⟩

/-- Extra ambient atom outside `P.atoms`: for `{0 ← }` over `A = {0, 1}`, `{0}` satisfies the
completion and is a supported model, while `{0, 1}` is a model of `P` contained in `A` that fails
the completion and is not supported. -/
example :
    let P : NormalProgram ℕ := {⟨0, ∅, ∅⟩}
    let A : Finset ℕ := {0, 1}
    have hPA : @NormalProgram.atoms ℕ (Classical.decEq ℕ) P ⊆ A := by
      intro a ha
      rw [@NormalProgram.mem_atoms _ (Classical.decEq _)] at ha
      rcases ha with ⟨r, hr, h⟩
      simp only [P, Finset.mem_singleton] at hr
      subst hr
      simp [A] at h ⊢
      exact Or.inl h
    (∀ φ ∈ (clark_completion P A hPA).1, φ ({0} : Set ℕ)) ∧
      IsSupportedModel P ({0} : Set ℕ) ∧
      P.IsModel ({0, 1} : Set ℕ) ∧
      ¬(∀ φ ∈ (clark_completion P A hPA).1, φ ({0, 1} : Set ℕ)) := by
  intro P A hPA
  have h0 : IsSupportedModel P ({0} : Set ℕ) := by
    refine ⟨?_, ?_⟩
    · intro r hr _
      simp only [P, Finset.mem_singleton] at hr
      subst hr
      exact Set.mem_singleton 0
    · intro a ha
      rw [Set.mem_singleton_iff] at ha
      subst ha
      exact ⟨⟨0, ∅, ∅⟩, by simp [P], rfl, by simp [GroundRule.BodyHolds]⟩
  have hmod01 : P.IsModel ({0, 1} : Set ℕ) := by
    intro r hr _
    simp only [P, Finset.mem_singleton] at hr
    subst hr
    simp
  have hnot01 : ¬IsSupportedModel P ({0, 1} : Set ℕ) := by
    intro h
    obtain ⟨r, hr, hhead, _⟩ := h.2 1 (by simp)
    simp only [P, Finset.mem_singleton] at hr
    subst hr
    simp at hhead
  refine ⟨((isModel_clarkCompletion_iff_isSupportedModel P A hPA {0}).mpr h0).2, h0, hmod01, ?_⟩
  intro hsat
  exact hnot01 ((isModel_clarkCompletion_iff_isSupportedModel P A hPA {0, 1}).mp
    ⟨by intro a ha; simp [A] at ha ⊢; exact ha, hsat⟩)

end CSLibExtTest.Languages.LogicProgramming.NormalProgram.ClarkCompletionModels
