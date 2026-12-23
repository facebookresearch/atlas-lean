/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.Quasicategory.LocalizationCriterion

/-!
# Tests for the criterion for localizations of simplicial sets

The hypotheses of `SSet.categoricalWeakEquivalence_restriction` are satisfied by the identity of a
quasicategory and the class of its equivalences.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open MathlibExt.AlgebraicTopology.QuasicategoricalModels
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial

universe u

namespace MathlibExtTest.AlgebraicTopology.Quasicategory.LocalizationCriterionTest

/- Every map extends along the identity, relatively to every inner fibration. -/
lemma extendsInverting_id {A : SSet.{u}} (H : A _⦋1⦌ → Prop) : SSet.ExtendsInverting (𝟙 A) H :=
  fun _ _ _ f _ h _ => ⟨f, Category.id_comp f, h.trans (Category.id_comp _)⟩

/- Maps between quasicategories send equivalences to equivalences. -/
lemma range_precomposition_id_le (A C : SSet.{u}) :
    SSet.Subcomplex.range (precomposition (𝟙 A) C) ≤ (mapping A C).fullEnhancedSubcategory
      fun a => ∀ e, IsEquivalenceEdge A e →
        IsEquivalenceEdge C (((mappingZero A C).symm a).app _ e) := by
  rw [SSet.range_le_fullEnhancedSubcategory_iff]
  exact fun _ _ he => he.map _

/- The criterion for the identity of a quasicategory and the class of its equivalences. -/
example (A C : SSet.{u}) [SSet.Quasicategory A] [SSet.Quasicategory C] :
    CategoricalWeakEquivalence
      (SSet.Subcomplex.lift (precomposition (𝟙 A) C) (range_precomposition_id_le A C)) := by
  refine SSet.categoricalWeakEquivalence_restriction (i := 𝟙 A) (ρ := 𝟙 A)
    (W := fun e => IsEquivalenceEdge A e) (extendsInverting_id fun e => IsEquivalenceEdge A e)
    (fun x => ⟨x, rfl⟩) (fun _ he => he) (fun _ he => he) (fun _ x _ => ⟨x, rfl⟩) rfl
    (fun _ he => he) (fst A Δ[1]) ?_ ?_ (fun a => SSet.isEquivalenceEdge_σ a)
    (fun a _ => SSet.isEquivalenceEdge_σ a) C _ (fun _ => Iff.rfl) _
  · rw [SSet.ι₀_fst]
  · rw [SSet.ι₁_fst]

end MathlibExtTest.AlgebraicTopology.Quasicategory.LocalizationCriterionTest
