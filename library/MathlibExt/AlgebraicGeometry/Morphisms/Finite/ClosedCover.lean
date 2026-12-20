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

Let `f : X ⟶ S` be a separated morphism of finite type, and let `X` be covered, as a set, by
finitely many closed subschemes `Z j`, each finite over `S`. Then `f` is finite
(`AlgebraicGeometry.IsFinite.of_isClosedImmersion_cover`).

The proof shows that `f` is proper with finite fibres. Universal closedness comes from the existence
part of the valuative criterion: the image of the point of `Spec K` lies in some `Z j`, so, `Spec K`
being reduced, the map `Spec K ⟶ X` factors through the closed immersion `Z j ⟶ X`, and the lift for
the finite, hence universally closed, morphism `Z j ⟶ S` gives the lift for `f`. The fibre of `f`
over a point of `S` is the union of the images of the fibres of the `Z j ⟶ S`, which are finite, so
`f` is locally quasi-finite. A proper locally quasi-finite morphism is finite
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

open CategoryTheory

universe u v

namespace AlgebraicGeometry

/-- **Finite unions of closed subschemes finite over the base.** Let `f : X ⟶ S` be a separated
morphism of schemes of finite type, and let `i j : Z j ⟶ X`, for `j` in a finite index type `ι`, be
closed immersions (closed subschemes of `X`) with each `Z j` finite over `S` (`i j ≫ f` finite),
whose underlying sets cover `X`. Then `f` is finite.

Compare The Stacks Project, Lemma 29.42.9 (Tag 03GN), for the universal closedness of `f`, and
Lemma 30.21.1 (Tag 02OG), finite morphisms as the proper morphisms with finite fibres over a locally
Noetherian base; here the conclusion holds over any base, by
`AlgebraicGeometry.IsFinite.of_isProper_of_locallyQuasiFinite`. -/
theorem IsFinite.of_isClosedImmersion_cover {X S : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]
    [LocallyOfFiniteType f] [QuasiCompact f] {ι : Type v} [Finite ι] {Z : ι → Scheme.{u}}
    (i : ∀ j, Z j ⟶ X) [∀ j, IsClosedImmersion (i j)] [∀ j, IsFinite (i j ≫ f)]
    (hcov : ⋃ j, Set.range (i j) = Set.univ) : IsFinite f := by
  have hmem (x : X) : ∃ j, x ∈ Set.range (i j) :=
    Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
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
