/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import MathlibExt.AlgebraicGeometry.VanishingIdeal

/-!
# Finite unions of closed subschemes finite over the base

Let `f : X ⟶ S` be a morphism locally of finite type, and let `X` be covered, as a set, by
finitely many closed subschemes `Z j`, each finite over `S`. Then `f` is finite
(`AlgebraicGeometry.IsFinite.of_isClosedImmersion_cover`). Neither separatedness nor
quasi-compactness of `f` is assumed: both follow from the cover, so the case of a separated
morphism of finite type is a special case.

The proof first shows that `f` is quasi-compact and separated. The preimage of a quasi-compact
open set `U` is the finite union of the images under the `i j` of the quasi-compact sets
`(i j ≫ f) ⁻¹' U`. The range of the diagonal of `f` is the finite union of the ranges of the
`i j ≫ Δ_f`, and `i j ≫ Δ_f` is the diagonal of `i j ≫ f` (a closed immersion, `i j ≫ f` being
finite, hence separated) followed by two base changes of `i j`, so each of these ranges is closed
and the diagonal, an immersion, is a closed immersion. It then shows that `f` is proper with
finite fibres. Universal closedness comes from the existence part of the valuative criterion: the
image of the point of `Spec K` lies in some `Z j`, so, `Spec K` being reduced, the map
`Spec K ⟶ X` factors through the closed immersion `Z j ⟶ X`, and the lift for the finite, hence
universally closed, morphism `Z j ⟶ S` gives the lift for `f`. The fibre of `f` over a point of
`S` is the union of the images of the fibres of the `Z j ⟶ S`, which are finite, so `f` is
locally quasi-finite. A proper locally quasi-finite morphism is finite
(`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`).

## References

* The Stacks Project, Lemma 29.42.9 (Tag 03GN): the image of a universally closed scheme under a
  surjective morphism over `S` is universally closed over `S`, and proper when it is separated and
  locally of finite type over `S`. This is the argument for universal closedness from the cover by
  the disjoint union of the `Z j`, which the proof here replaces by the valuative criterion.
* The Stacks Project, Lemma 30.21.1 (Tag 02OG): over a locally Noetherian base, a morphism is finite
  if and only if it is proper with finite fibres.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace AlgebraicGeometry

/-- **Finite unions of closed subschemes finite over the base.** Let `f : X ⟶ S` be a morphism
of schemes locally of finite type, and let `i j : Z j ⟶ X`, for `j` in a finite index type `ι`, be
closed immersions (closed subschemes of `X`) with each `Z j` finite over `S` (`i j ≫ f` finite),
whose underlying sets cover `X`. Then `f` is finite. Separatedness and quasi-compactness of `f` are
not assumed: they follow from the cover, so the case of a separated morphism of finite type is a
special case.

Compare The Stacks Project, Lemma 29.42.9 (Tag 03GN), for the universal closedness of `f`, and
Lemma 30.21.1 (Tag 02OG), finite morphisms as the proper morphisms with finite fibres over a locally
Noetherian base; here the conclusion holds over any base, by
`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`. -/
theorem IsFinite.of_isClosedImmersion_cover {X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] {ι : Type v} [Finite ι] {Z : ι → Scheme.{u}}
    (i : ∀ j, Z j ⟶ X) [∀ j, IsClosedImmersion (i j)] [∀ j, IsFinite (i j ≫ f)]
    (hcov : ⋃ j, Set.range (i j) = Set.univ) : IsFinite f := by
  have hmem (x : X) : ∃ j, x ∈ Set.range (i j) :=
    Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
  have : QuasiCompact f := by
    rw [quasiCompact_iff]
    intro U hU hU'
    have heq : f ⁻¹' U = ⋃ j, i j '' ((i j ≫ f) ⁻¹' U) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image, Scheme.Hom.comp_apply]
      constructor
      · intro hx
        obtain ⟨j, z, rfl⟩ := hmem x
        exact ⟨j, z, hx, rfl⟩
      · rintro ⟨j, z, hz, rfl⟩
        exact hz
    rw [heq]
    exact isCompact_iUnion fun j ↦
      ((QuasiCompact.isCompact_preimage (f := i j ≫ f) U hU hU').image (i j).continuous)
  have : IsSeparated f := by
    have hclosedj (j : ι) : IsClosed (Set.range (i j ≫ pullback.diagonal f)) := by
      let a₁ := pullback.map (i j ≫ f) (i j ≫ f) f (i j ≫ f) (i j) (𝟙 _) (𝟙 S) (by simp)
        (by simp)
      let a₂ := pullback.map f (i j ≫ f) f f (𝟙 X) (i j) (𝟙 S) (by simp) (by simp)
      have h₁ : IsPullback a₁ (pullback.fst (i j ≫ f) (i j ≫ f)) (pullback.fst f (i j ≫ f))
          (i j) := by
        refine IsPullback.of_right (h₁₂ := pullback.snd f (i j ≫ f)) (h₂₂ := f)
          (v₁₃ := i j ≫ f) ?_ (by simp [a₁]) (IsPullback.of_hasPullback f (i j ≫ f)).flip
        have : a₁ ≫ pullback.snd f (i j ≫ f) = pullback.snd (i j ≫ f) (i j ≫ f) := by
          simp [a₁]
        rw [this]
        exact (IsPullback.of_hasPullback (i j ≫ f) (i j ≫ f)).flip
      have h₂ : IsPullback a₂ (pullback.snd f (i j ≫ f)) (pullback.snd f f) (i j) := by
        refine IsPullback.of_right (h₁₂ := pullback.fst f f) (h₂₂ := f) (v₁₃ := f) ?_
          (by simp [a₂]) (IsPullback.of_hasPullback f f)
        have : a₂ ≫ pullback.fst f f = pullback.fst f (i j ≫ f) := by simp [a₂]
        rw [this]
        exact IsPullback.of_hasPullback f (i j ≫ f)
      have : IsClosedImmersion a₁ := MorphismProperty.of_isPullback h₁.flip inferInstance
      have : IsClosedImmersion a₂ := MorphismProperty.of_isPullback h₂.flip inferInstance
      have hw : i j ≫ pullback.diagonal f = pullback.diagonal (i j ≫ f) ≫ a₁ ≫ a₂ := by
        ext <;> simp [a₁, a₂]
      rw [hw]
      exact (pullback.diagonal (i j ≫ f) ≫ a₁ ≫ a₂).isClosedEmbedding.isClosed_range
    have hrange : Set.range (pullback.diagonal f) =
        ⋃ j, Set.range (i j ≫ pullback.diagonal f) := by
      ext w
      simp only [Set.mem_range, Set.mem_iUnion, Scheme.Hom.comp_apply]
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨j, z, rfl⟩ := hmem x
        exact ⟨j, z, rfl⟩
      · rintro ⟨j, z, rfl⟩
        exact ⟨_, rfl⟩
    have hclosed : IsClosed (Set.range (pullback.diagonal f)) := by
      rw [hrange]
      exact isClosed_iUnion_of_finite hclosedj
    exact ⟨IsClosedImmersion.of_isPreimmersion _ hclosed⟩
  have : UniversallyClosed f := by
    refine UniversallyClosed.of_valuativeCriterion f fun S ↦ ?_
    obtain ⟨x₀⟩ : Nonempty (Spec (.of S.K)) := inferInstance
    obtain ⟨j, hj⟩ := hmem (S.i₁ x₀)
    have hrange : Set.range S.i₁.base ⊆ Set.range (i j).base := by
      rintro _ ⟨x, rfl⟩
      rw [Subsingleton.elim x x₀]
      exact hj
    obtain ⟨g, hg, -⟩ :=
      IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced (i j) S.i₁ hrange
    have hE : ValuativeCriterion.Existence (i j ≫ f) := by
      have h : UniversallyClosed (i j ≫ f) := inferInstance
      rw [UniversallyClosed.eq_valuativeCriterion] at h
      exact h.1
    have sq : CommSq g (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))) (i j ≫ f) S.i₂ :=
      ⟨by rw [← Category.assoc, hg]; exact S.commSq.w⟩
    let S' : ValuativeCommSq (i j ≫ f) := { S with i₁ := g, commSq := sq }
    obtain ⟨⟨l, hl₁, hl₂⟩⟩ := (hE S').exists_lift
    exact ⟨⟨⟨l ≫ i j, by rw [← Category.assoc, hl₁, hg], by rw [Category.assoc]; exact hl₂⟩⟩⟩
  have : IsProper f := ⟨⟩
  have : LocallyQuasiFinite f := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton f fun s ↦ ?_
    refine (Set.finite_iUnion fun j ↦
      ((i j ≫ f).finite_preimage_singleton s).image (i j)).subset ?_
    intro x hx
    obtain ⟨j, z, rfl⟩ := hmem x
    exact Set.mem_iUnion.mpr ⟨j, z, by simpa using hx, rfl⟩
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end AlgebraicGeometry
