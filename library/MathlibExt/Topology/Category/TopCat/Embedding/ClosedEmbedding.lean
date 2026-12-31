/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
public import Mathlib.Topology.Maps.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Closed embeddings in `TopCat`

Morphism property `TopCat.closedEmbeddings` for closed embeddings, defined via
`Topology.IsClosedEmbedding` on the underlying map (`f.hom`). Provides
`IsMultiplicative`, `RespectsIso`, `IsStableUnderBaseChange`, and
`IsStableUnderCobaseChange` (pushout stability) via `IsClosedEmbedding`
adapters and `TopCat` (co)limit APIs.

Pushout stability is proved via the modern `Limits.Types` pushout APIs:
`pushoutCocone_inr_injective_of_isColimit` for injectivity,
`isPullback_of_isPushout` for the required preimage identification, and
`TopCat.isClosed_iff_of_isColimit` for closed images, finishing with
`IsClosedEmbedding.of_continuous_injective_isClosedMap`. The
`IsStableUnderCobaseChange` instance is oriented via `sq.flip`.
-/

@[expose] public section

universe u

open CategoryTheory Limits Topology

namespace TopCat

/-- Morphism property of being a closed embedding in `TopCat`. -/
def closedEmbeddings : MorphismProperty TopCat.{u} :=
  fun _ _ f => IsClosedEmbedding f.hom

/-- A morphism satisfies `closedEmbeddings` if and only if its underlying continuous map is a
closed embedding. -/
@[simp]
lemma closedEmbeddings_iff {X Y : TopCat.{u}} (f : X ⟶ Y) :
    closedEmbeddings f ↔ IsClosedEmbedding f.hom :=
  Iff.rfl

/-- A morphism satisfies `closedEmbeddings` if and only if its underlying function is a closed
embedding. -/
@[simp]
lemma mem_closedEmbeddings {X Y : TopCat.{u}} (f : X ⟶ Y) :
    closedEmbeddings f ↔ IsClosedEmbedding (f : X → Y) :=
  Iff.rfl

/-- Identities are closed embeddings, and closed embeddings are closed under composition. -/
instance instIsMultiplicativeClosedEmbeddings : closedEmbeddings.IsMultiplicative where
  id_mem _ := IsClosedEmbedding.id
  comp_mem _ _ hf hg := hg.comp hf

/-- Composing a closed embedding with an isomorphism gives a closed embedding. -/
instance instRespectsIsoClosedEmbeddings : closedEmbeddings.RespectsIso :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f _ =>
    (TopCat.homeoOfIso (asIso f)).isClosedEmbedding

private lemma fst_isClosedEmbedding_of_right {X Y S : TopCat.{u}} (f : X ⟶ S)
    {g : Y ⟶ S} (hg : IsClosedEmbedding g.hom) :
    IsClosedEmbedding (pullback.fst f g).hom := by
  refine ⟨fst_isEmbedding_of_right f hg.isEmbedding, ?_⟩
  convert hg.isClosed_range.preimage f.hom.continuous using 1
  ext x
  simp [pullback_fst_range, eq_comm]

/-- Closed embeddings are stable under base change in `TopCat`. -/
instance instIsStableUnderBaseChangeClosedEmbeddings : closedEmbeddings.IsStableUnderBaseChange :=
  MorphismProperty.IsStableUnderBaseChange.mk' fun _ _ _ _ _ _ hg => by
    simpa [closedEmbeddings] using fst_isClosedEmbedding_of_right _ hg

section Pushout

variable {X₁ X₂ X₃ X₄ : TopCat.{u}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃}
  {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}

-- Minimal modern exact-pin API: closed embeddings stable under cobase change.
-- Proof route: map TopCat pushout through `forget TopCat`;
-- obtain injectivity of the pushed-out leg from
-- `Limits.Types.pushoutCocone_inr_injective_of_isColimit`;
-- identify required preimage/image using `Limits.Types.isPullback_of_isPushout`;
-- prove closed images with `TopCat.isClosed_iff_of_isColimit`;
-- finish with `IsClosedEmbedding.of_continuous_injective_isClosedMap`.
-- Instance orientation via `sq.flip`.

/-- In a pushout square whose map `t : X₁ ⟶ X₂` is injective, the opposite map `b : X₃ ⟶ X₄` is
injective. -/
private lemma injective_of_isPushout (sq : IsPushout t l r b) (ht : Function.Injective t) :
    Function.Injective b :=
  Types.pushoutCocone_inr_injective_of_isColimit (sq.map (forget TopCat)).isColimit ht

/-- In a pushout square whose map `t : X₁ ⟶ X₂` is a closed embedding, a subset `F` of `X₃` is
closed if and only if its image in the pushout `X₄` is closed. -/
lemma isClosed_image_iff_of_isPushout (sq : IsPushout t l r b)
    (ht : IsClosedEmbedding t) (F : Set X₃) :
    IsClosed (b '' F) ↔ IsClosed F := by
  have hb := injective_of_isPushout sq ht.injective
  refine ⟨fun hF => hb.preimage_image F ▸ hF.preimage b.hom.continuous, fun hF => ?_⟩
  have h_eq_r : r ⁻¹' (b '' F) = t '' (l ⁻¹' F) := by
    ext x₂
    constructor
    · rintro ⟨x₃, hx₃, h⟩
      obtain ⟨s, rfl, rfl⟩ := Types.exists_of_isPullback
        (Types.isPullback_of_isPushout (sq.map (forget TopCat)) ht.injective) x₂ x₃ h.symm
      exact ⟨s, hx₃, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨l s, hs, (ConcreteCategory.congr_hom sq.w s).symm⟩
  have hr : IsClosed (r ⁻¹' (b '' F)) :=
    h_eq_r ▸ ht.isClosedMap _ (hF.preimage l.hom.continuous)
  refine (isClosed_iff_of_isColimit sq.cocone sq.isColimit (b '' F)).mpr ?_
  rintro (_ | _ | _)
  · exact hr.preimage t.hom.continuous
  · exact hr
  · exact (hb.preimage_image F).symm ▸ hF

/-- The pushout `b : X₃ ⟶ X₄` of a closed embedding `t : X₁ ⟶ X₂` is a closed embedding. -/
lemma isClosedEmbedding_of_isPushout (sq : IsPushout t l r b)
    (ht : IsClosedEmbedding t) : IsClosedEmbedding b :=
  .of_continuous_injective_isClosedMap b.hom.continuous (injective_of_isPushout sq ht.injective)
    fun F hF => (isClosed_image_iff_of_isPushout sq ht F).mpr hF

/-- Closed embeddings are stable under cobase change in `TopCat`. -/
instance instIsStableUnderCobaseChangeClosedEmbeddings :
    closedEmbeddings.{u}.IsStableUnderCobaseChange where
  of_isPushout {A A' B B'} {f : A ⟶ A'} {g : A ⟶ B} {f' : B ⟶ B'} {g' : A' ⟶ B'}
      (sq : IsPushout g f f' g') (hf : closedEmbeddings f) : closedEmbeddings f' :=
    isClosedEmbedding_of_isPushout sq.flip hf

end Pushout

end TopCat
