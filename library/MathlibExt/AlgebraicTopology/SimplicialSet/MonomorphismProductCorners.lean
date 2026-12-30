/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Product corners and their image unions

The actual pushout-product of two monomorphisms is identified, over its
unchanged product target, with the union of their image subcomplexes.
The image criterion in each degree, `mem_range_pushoutProduct_iff`, holds
for arbitrary morphisms, not only for monomorphisms; the case of two
monomorphisms, and in particular of subcomplex inclusions, is a special case.

The original development is by Tsutomu Okano.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace SSet

variable {A B K L : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) [Mono i] [Mono j]

/-- The actual product corner is the union of the two image subcomplexes. -/
def pushoutProductUnionIso :
    (Arrow.mk i □ Arrow.mk j) ≅
      Arrow.mk ((Subcomplex.range i).unionProd (Subcomplex.range j)).ι := by
  let eᵢ : Arrow.mk i ≅ Arrow.mk (Subcomplex.range i).ι :=
    Arrow.isoMk' i (Subcomplex.range i).ι
      (asIso (Subcomplex.toRange i)) (Iso.refl B) (by simp)
  let eⱼ : Arrow.mk j ≅ Arrow.mk (Subcomplex.range j).ι :=
    Arrow.isoMk' j (Subcomplex.range j).ι
      (asIso (Subcomplex.toRange j)) (Iso.refl L) (by simp)
  let sq₀ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let sq₁ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (Subcomplex.range i).ι j
  let E₀ := Functor.PushoutObjObj.ι_iso_of_iso_left
    (F := curriedTensor SSet.{u}) (f₁ := Arrow.mk i)
    (f₁' := Arrow.mk (Subcomplex.range i).ι) (f₂ := Arrow.mk j) sq₀ sq₁ eᵢ
  let E₁ := Functor.PushoutObjObj.ι_iso_of_iso_right
    (F := curriedTensor SSet.{u}) (f₁ := Arrow.mk (Subcomplex.range i).ι)
    (f₂ := Arrow.mk j) (f₂' := Arrow.mk (Subcomplex.range j).ι) sq₁
    (Subcomplex.unionProd.pushoutObjObj (Subcomplex.range i) (Subcomplex.range j)) eⱼ
  exact E₀ ≪≫ E₁

/-- The union comparison leaves the actual product target fixed. -/
@[simp]
lemma pushoutProductUnionIso_hom_right :
    (pushoutProductUnionIso i j).hom.right = 𝟙 (B ⊗ L) := by
  simp [pushoutProductUnionIso]

/-- The source comparison commutes strictly with the union inclusion. -/
@[reassoc (attr := simp)]
lemma pushoutProductUnionIso_hom_left_comp_ι :
    (pushoutProductUnionIso i j).hom.left ≫
        ((Subcomplex.range i).unionProd (Subcomplex.range j)).ι =
      (Arrow.mk i □ Arrow.mk j).hom := by
  simp

omit [Mono i] [Mono j] in
/-- For arbitrary morphisms `i` and `j` (neither needs to be a monomorphism), a pair lies in the
degreewise image of the actual pushout-product precisely when at least one coordinate comes
from its corresponding source. -/
lemma mem_range_pushoutProduct_iff (n : SimplexCategoryᵒᵖ) (b : B.obj n) (l : L.obj n) :
    (b, l) ∈ Set.range ((Arrow.mk i □ Arrow.mk j).hom.app n) ↔
      l ∈ Set.range (j.app n) ∨ b ∈ Set.range (i.app n) := by
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  have hP := sq.isPushout.app n
  have hl (y : (B ⊗ K : SSet.{u}).obj n) : sq.ι.app n (sq.inl.app n y) = (y.1, j.app n y.2) :=
    congrArg (fun f : (B ⊗ K : SSet.{u}) ⟶ B ⊗ L => f.app n y) sq.inl_ι
  have hr (z : (A ⊗ L : SSet.{u}).obj n) : sq.ι.app n (sq.inr.app n z) = (i.app n z.1, z.2) :=
    congrArg (fun f : (A ⊗ L : SSet.{u}) ⟶ B ⊗ L => f.app n z) sq.inr_ι
  change (b, l) ∈ Set.range (sq.ι.app n) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ | ⟨z, rfl⟩ := Types.eq_or_eq_of_isPushout hP x
    · left
      rw [hl] at hx
      exact ⟨y.2, (Prod.ext_iff.mp hx).2⟩
    · right
      rw [hr] at hx
      exact ⟨z.1, (Prod.ext_iff.mp hx).1⟩
  · rintro (⟨k, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨sq.inl.app n (b, k), hl (b, k)⟩
    · exact ⟨sq.inr.app n (a, l), hr (a, l)⟩

end SSet
