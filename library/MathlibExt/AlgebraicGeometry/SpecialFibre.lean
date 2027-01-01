/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-!
# The special fibre over a local ring

Let `R` be a local ring with residue field `k`. The morphism `Spec k ⟶ Spec R` is a closed
immersion whose image is the closed point. For a scheme `X` over `Spec R`, the image of the
special fibre `X ×_R Spec k ⟶ X` is the fibre over the closed point; when `R` is a
one-dimensional local domain that is not a field, it is the complement of the fibre over the
generic point. The case of a discrete valuation ring is a special case.

## Main results

* `AlgebraicGeometry.range_specMap_residue`: the image of `Spec k ⟶ Spec R` is the closed point.
* `AlgebraicGeometry.range_pullback_fst_specMap_residue`: the image of the special fibre of
  `f : X ⟶ Spec R` in `X` is `f ⁻¹' {closedPoint R}`.
* `AlgebraicGeometry.range_pullback_fst_specMap_residue_eq_compl`: over a one-dimensional local
  domain that is not a field (for example, a discrete valuation ring), that image is the
  complement of `f ⁻¹' {genericPoint (Spec R)}`.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

-- `Spec k ⟶ Spec R` is a closed immersion, for a local ring `R` with residue field `k`.
instance isClosedImmersion_specMap_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :=
  IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective

/-- **The image of `Spec k ⟶ Spec R` is the closed point.** For a local ring `R` with residue
field `k`, the morphism `Spec k ⟶ Spec R` induced by the residue map has image the closed point of
`Spec R`. -/
theorem range_specMap_residue (R : Type u) [CommRing R] [IsLocalRing R] :
    Set.range (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) =
      {IsLocalRing.closedPoint R} := by
  obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of (IsLocalRing.ResidueField R))) := inferInstance
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨y, IsLocalRing.PrimeSpectrum.comap_residue R y⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact IsLocalRing.PrimeSpectrum.comap_residue R x

/-- **The special fibre is the fibre over the closed point.** Let `R` be a local ring with
residue field `k` and `f : X ⟶ Spec R` a morphism of schemes. The image of the projection
`X ×_R Spec k ⟶ X` is the set of points of `X` lying over the closed point of `Spec R`. -/
theorem range_pullback_fst_specMap_residue {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R)) :
    Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) =
      f ⁻¹' {IsLocalRing.closedPoint R} := by
  rw [Scheme.Pullback.range_fst, range_specMap_residue]

/-- **Over a one-dimensional local domain, the special fibre is the complement of the generic
fibre.** Let `R` be a local domain of Krull dimension at most one that is not a field, with residue
field `k`, and `f : X ⟶ Spec R` a morphism of schemes. The image of the projection
`X ×_R Spec k ⟶ X` is the set of points of `X` not lying over the generic point of `Spec R`.
The statement over a discrete valuation ring is a special case; for a DVR the hypothesis
`hR : ¬ IsField R` is discharged automatically. -/
theorem range_pullback_fst_specMap_residue_eq_compl {R : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] [Ring.KrullDimLE 1 R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    (hR : ¬ IsField R := by exact IsDiscreteValuationRing.not_isField R) :
    Set.range (pullback.fst f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) =
      (f ⁻¹' {genericPoint (Spec (CommRingCat.of R))})ᶜ := by
  have : IsDomain (CommRingCat.of R) := ‹_›
  rw [range_pullback_fst_specMap_residue, genericPoint_eq_bot_of_affine]
  ext x
  simp only [Set.mem_preimage, Set.mem_compl_iff]
  have hne : (⊥ : PrimeSpectrum R) ≠ IsLocalRing.closedPoint R := by
    intro h
    exact hR ((IsLocalRing.isField_iff_maximalIdeal_eq).mpr (congrArg PrimeSpectrum.asIdeal h).symm)
  rcases IsLocalRing.Ring.KrullDimLE.eq_bot_or_eq_top (f x) with h | h
  · exact ⟨fun h' => absurd (h.symm.trans h') hne, fun h' => absurd h h'⟩
  · exact ⟨fun h' h'' => hne (h''.symm.trans h'), fun _ => h⟩

end AlgebraicGeometry
