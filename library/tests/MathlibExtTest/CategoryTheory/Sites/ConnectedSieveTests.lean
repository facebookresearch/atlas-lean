/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.IsConnected
import MathlibExt.CategoryTheory.Sites.ConnectedSieve

/-! # Tests for connected covering sieves -/

namespace CategoryTheory.ConnectedSieveTests

open Limits Opposite

private def zeroArrow (X : ℕ) : (0 : ℕ) ⟶ X := homOfLE (Nat.zero_le X)

private def atomicNat : GrothendieckTopology ℕ :=
  GrothendieckTopology.atomic fun left right ↦
    ⟨0, zeroArrow _, zeroArrow _, Subsingleton.elim (zeroArrow _ ≫ left) (zeroArrow _ ≫ right)⟩

private instance : atomicNat.IsLocallyConnectedSite where
  isConnected_of_mem := by
    intro X S hcover
    obtain ⟨Y, f, hf⟩ := hcover
    have hz : S (zeroArrow X) := by
      have hcomp : zeroArrow Y ≫ f = zeroArrow X := Subsingleton.elim _ _
      rw [← hcomp]
      exact S.downward_closed hf (zeroArrow Y)
    let anchor := S.arrows.categoryMk (zeroArrow X) hz
    apply isConnected_of_isInitial (x := anchor)
    refine IsInitial.ofUniqueHom (fun arrow ↦ ⟨Over.homMk (zeroArrow arrow.obj.left)
      (Subsingleton.elim _ _)⟩) ?_
    intro arrow f
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext (Subsingleton.elim _ _)

-- The site has no terminal object; the connectedness condition concerns its covering sieves.
example : ¬ HasTerminal ℕ := by
  intro h
  let := h
  exact (Nat.not_succ_le_self _) (leOfHom (terminal.from (Nat.succ (⊤_ ℕ))))

private def properCover : Sieve (2 : ℕ) where
  arrows Y _ := Y ≤ 1
  downward_closed hf g := (leOfHom g).trans hf

private def oneToTwo : (1 : ℕ) ⟶ (2 : ℕ) := homOfLE (by decide)

private theorem properCover_zero : properCover (zeroArrow 2) := Nat.zero_le 1

private theorem properCover_mem : properCover ∈ atomicNat 2 := ⟨1, oneToTwo, le_rfl⟩

example : properCover ≠ ⊤ := by
  intro h
  have hin : properCover (𝟙 (2 : ℕ)) := h ▸ trivial
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hin

-- An arbitrary matching family on the proper cover glues. Its amalgamation has the prescribed
-- value along both nonidentity covering arrows, in particular along 1 ⟶ 2.
example (A : Type) (values : properCover.arrows.FamilyOfElements ((Functor.const ℕᵒᵖ).obj A))
    (matching : values.Compatible) :
    ∃! a : A, a = values (zeroArrow 2) properCover_zero ∧ a = values oneToTwo le_rfl := by
  obtain ⟨a, ha, unique⟩ :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_const_obj atomicNat A) properCover
      properCover_mem values matching
  refine ⟨a, ⟨ha (zeroArrow 2) properCover_zero, ha oneToTwo le_rfl⟩, ?_⟩
  intro b hb
  exact hb.1.trans (ha (zeroArrow 2) properCover_zero).symm

example : ¬ (⊤ : GrothendieckTopology ℕ).IsLocallyConnectedSite :=
  (⊤ : GrothendieckTopology ℕ).not_isLocallyConnectedSite_of_bot_mem
    (X := 2) GrothendieckTopology.top_covering

-- In fact, Boolean constants fail sheaf descent when the empty sieve covers.
example : ¬ Presheaf.IsSheaf (⊤ : GrothendieckTopology ℕ) ((Functor.const ℕᵒᵖ).obj Bool) := by
  intro h
  let S : Sieve (2 : ℕ) := ⊥
  let values : S.arrows.FamilyOfElements ((Functor.const ℕᵒᵖ).obj Bool) := fun _ _ _ ↦ true
  have matching : values.Compatible := by
    intro _ _ _ _ _ _ _ h₁
    exact False.elim h₁
  obtain ⟨a, _, unique⟩ := (isSheaf_iff_isSheaf_of_type _ _).mp h S
    GrothendieckTopology.top_covering values matching
  have all (b : Bool) : b = a := unique b fun _ _ hb ↦ False.elim hb
  exact Bool.false_ne_true ((all false).trans (all true).symm)

end CategoryTheory.ConnectedSieveTests
