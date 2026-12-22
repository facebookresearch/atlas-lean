/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.SpectralSequence.ComplexShape

/-!
# A page complex from adjacent exact-couple maps

For k_i : E_i → D_i and j_i : D_i → E_{i+a} with j_i;k_{i+a}=0,
the differential k_i;j_i squares to zero. The explicit index step a is given
to the native cochain constructor, which produces the up' a complex shape.
-/

@[expose] public noncomputable section

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]

/-- The factorization of a page differential through the exact-couple object gives its square-zero law. -/
noncomputable def ofSquareZeroFactorizations
    {κ : Type*} [AddRightCancelSemigroup κ] (a : κ)
    (E D : κ → C) (k : ∀ i, E i ⟶ D i)
    (j : ∀ i, D i ⟶ E (i + a))
    (hjk : ∀ i, j i ≫ k (i + a) = 0) :
    HomologicalComplex C (ComplexShape.up' a) := by
  classical
  letI : One κ := ⟨a⟩
  exact CochainComplex.of E (fun i => k i ≫ j i) (by
    intro i
    change (k i ≫ j i) ≫ (k (i + a) ≫ j (i + a)) = 0
    rw [Category.assoc,
      ← Category.assoc (j i) (k (i + a)) (j (i + a)),
      hjk i, Limits.zero_comp, Limits.comp_zero])

/-- The page constructor retains the given graded objects. -/
@[simp]
lemma ofSquareZeroFactorizations_X
    {κ : Type*} [AddRightCancelSemigroup κ] (a : κ)
    (E D : κ → C) (k : ∀ i, E i ⟶ D i)
    (j : ∀ i, D i ⟶ E (i + a))
    (hjk : ∀ i, j i ≫ k (i + a) = 0) (i : κ) :
    (ofSquareZeroFactorizations a E D k j hjk).X i = E i := rfl

/-- The adjacent page differential is the actual k;j factorization. -/
@[simp]
lemma ofSquareZeroFactorizations_d_step
    {κ : Type*} [AddRightCancelSemigroup κ] (a : κ)
    (E D : κ → C) (k : ∀ i, E i ⟶ D i)
    (j : ∀ i, D i ⟶ E (i + a))
    (hjk : ∀ i, j i ≫ k (i + a) = 0) (i : κ) :
    (ofSquareZeroFactorizations a E D k j hjk).d i (i + a) = k i ≫ j i := by
  classical
  change (if h : i + a = i + a then
      (k i ≫ j i) ≫ eqToHom (congrArg E h) else 0) = k i ≫ j i
  simp only [dif_pos rfl, eqToHom_refl, Category.comp_id]

/-- A nonadjacent page differential is zero by the actual up' shape. -/
lemma ofSquareZeroFactorizations_d_of_ne
    {κ : Type*} [AddRightCancelSemigroup κ] (a : κ)
    (E D : κ → C) (k : ∀ i, E i ⟶ D i)
    (j : ∀ i, D i ⟶ E (i + a))
    (hjk : ∀ i, j i ≫ k (i + a) = 0) (i i' : κ) (h : i + a ≠ i') :
    (ofSquareZeroFactorizations a E D k j hjk).d i i' = 0 :=
  (ofSquareZeroFactorizations a E D k j hjk).shape i i' (by
    change i + a ≠ i'
    exact h)

/-- Every page differential followed by k is zero. -/
lemma ofSquareZeroFactorizations_d_comp_k
    {κ : Type*} [AddRightCancelSemigroup κ] (a : κ)
    (E D : κ → C) (k : ∀ i, E i ⟶ D i)
    (j : ∀ i, D i ⟶ E (i + a))
    (hjk : ∀ i, j i ≫ k (i + a) = 0) (i i' : κ) :
    (ofSquareZeroFactorizations a E D k j hjk).d i i' ≫ k i' = 0 := by
  classical
  by_cases h : i + a = i'
  · subst i'
    rw [ofSquareZeroFactorizations_d_step a E D k j hjk i]
    change (k i ≫ j i) ≫ k (i + a) = (0 : E i ⟶ D (i + a))
    rw [Category.assoc, hjk i, Limits.comp_zero]
  · rw [ofSquareZeroFactorizations_d_of_ne a E D k j hjk i i' h]
    change (0 : E i ⟶ E i') ≫ k i' = (0 : E i ⟶ D i')
    exact Limits.zero_comp

/-- The factor j lands in cycles against every outgoing page differential. -/
lemma ofSquareZeroFactorizations_j_comp_d
    {κ : Type*} [AddRightCancelSemigroup κ] (a : κ)
    (E D : κ → C) (k : ∀ i, E i ⟶ D i)
    (j : ∀ i, D i ⟶ E (i + a))
    (hjk : ∀ i, j i ≫ k (i + a) = 0) (i i' : κ) :
    j i ≫ (ofSquareZeroFactorizations a E D k j hjk).d (i + a) i' = 0 := by
  classical
  by_cases h : (i + a) + a = i'
  · subst i'
    rw [ofSquareZeroFactorizations_d_step a E D k j hjk (i + a)]
    change j i ≫ (k (i + a) ≫ j (i + a)) = (0 : D i ⟶ E ((i + a) + a))
    rw [← Category.assoc (j i) (k (i + a)) (j (i + a)), hjk i, Limits.zero_comp]
  · rw [ofSquareZeroFactorizations_d_of_ne a E D k j hjk (i + a) i' h]
    change j i ≫ (0 : E (i + a) ⟶ E i') = (0 : D i ⟶ E i')
    exact Limits.comp_zero

end HomologicalComplex
