/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- The affine part of fieldEtaleRefinement adapts fieldFiniteGalois_refines
-- by @toskua in MathlibExt/AlgebraicGeometry/Sites/FieldFiniteGaloisNeighborhoods.lean
-- under the same copyright and license as this file.
module

public import MathlibExt.AlgebraicGeometry.GeometricResidueLength

/-!
# Étale neighbourhoods over a finite extension of fields

For a pointed étale neighbourhood over the extension, retain its separable part
over the bottom field. This finite separable field suffices to recover the
neighbourhood over any field containing the extension and the separable part.
-/

public section
namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry
open scoped TensorProduct

variable {k L Ω : Type} [Field k] [Field L] [Field Ω]

/-- A lift from a field Ω to an étale scheme over a field L factors through
a finite separable intermediate field of Ω/L. The affine step follows
`AlgebraicGeometry.Scheme.DerivedSections.fieldFiniteGalois_refines`. Taking
the image of the affine algebra works for arbitrary Ω, even when Ω is
transcendental over L. -/
theorem fieldEtaleRefinement [Algebra L Ω] (U : (Spec (.of L)).Etale)
    (z : Spec (.of Ω) ⟶ U.left) (hz : z ≫ U.hom = Spec.algebraMap L Ω) :
    ∃ E : IntermediateField L Ω, Module.Finite L E ∧ Algebra.IsSeparable L E ∧
      ∃ u : Spec (.of E) ⟶ U.left, Spec.algebraMap E Ω ≫ u = z := by
  obtain ⟨A, j, _, hj, _⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := z default) (U := ⊤) (by simp)
  have h : Set.range z ⊆ Set.range j := by
    rintro _ ⟨a, rfl⟩
    rwa [Subsingleton.elim a default]
  let y := IsOpenImmersion.lift j z h
  have hy : y ≫ j = z := IsOpenImmersion.lift_fac j z h
  let : Algebra L A := (Spec.preimage (j ≫ U.hom)).hom.toAlgebra
  have hj' : Spec.algebraMap L A = j ≫ U.hom := Spec.map_preimage _
  have : Algebra.Etale L A := by
    apply RingHom.etale_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Etale)).mp
    rw [Spec.map_preimage]
    infer_instance
  have := Algebra.FormallyUnramified.finite_of_free L A
  let f : A →ₐ[L] Ω := Spec.homEquivAlgHom ⟨y, by rw [hj', ← Category.assoc, hy, hz]⟩
  have : Module.Finite L f.range :=
    Module.Finite.of_surjective f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  let E := Algebra.IsAlgebraic.toIntermediateField f.range
  have : Module.Finite L E := inferInstanceAs (Module.Finite L f.range)
  have : Algebra.FormallyUnramified L E :=
    Algebra.FormallyUnramified.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  refine ⟨E, inferInstance, Algebra.FormallyUnramified.isSeparable L E,
    Spec.map (CommRingCat.ofHom f.rangeRestrict.toRingHom) ≫ j, ?_⟩
  rw [← Category.assoc, show Spec.algebraMap E Ω ≫ _ = y from
    (Spec.map_comp _ _).symm.trans (Spec.map_preimage y), hy]

/-- For fields Ω/L/k with L/k finite, a pointed étale neighbourhood over L
admits a finite separable subfield F of Ω/k with the following property.
A factorization of the point through a field H over L lifts to the neighbourhood
as soon as the fixed map to Spec F also factors through Spec H. -/
theorem fieldEtaleDescent (k L Ω : Type) [Field k] [Field L] [Field Ω]
    [Algebra k L] [Module.Finite k L] [Algebra L Ω] [Algebra k Ω] [IsScalarTower k L Ω]
    (U : (Spec (.of L)).Etale) (z : Spec (.of Ω) ⟶ U.left)
    (hz : z ≫ U.hom = Spec.algebraMap L Ω) :
    ∃ F : IntermediateField k Ω, Module.Finite k F ∧ Algebra.IsSeparable k F ∧
      ∀ (H : Type) [Field H] (v : Spec (.of Ω) ⟶ Spec (.of H))
        (r : Spec (.of H) ⟶ Spec (.of L)), v ≫ r = Spec.algebraMap L Ω →
        ∀ b : Spec (.of H) ⟶ Spec (.of F), v ≫ b = Spec.algebraMap F Ω →
          ∃ g : Spec (.of H) ⟶ U.left, v ≫ g = z := by
  obtain ⟨E, hfin, hsep, u, hu⟩ := fieldEtaleRefinement U z hz
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := FiniteDimensional.trans k L E
  let D := separableClosure k E
  let μ := (IsScalarTower.toAlgHom k E Ω).comp D.val
  let F := μ.fieldRange
  have : Module.Finite k F := Module.Finite.of_surjective
    μ.equivFieldRange.toLinearEquiv.toLinearMap μ.equivFieldRange.surjective
  have hF : Algebra.IsSeparable k F := by
    apply (le_separableClosure_iff ..).mp
    rintro _ ⟨a, rfl⟩
    exact IsSeparable.map μ μ.injective (Algebra.IsSeparable.isSeparable k a)
  refine ⟨F, inferInstance, hF, ?_⟩
  intro H _ v r hr b hb
  let : Algebra L H := (Spec.preimage r).hom.toAlgebra
  let η : H →ₐ[L] Ω := Spec.homEquivAlgHom
    ⟨v, by rw [show Spec.algebraMap L H = r from Spec.map_preimage r, hr]⟩
  have hE : E ≤ η.fieldRange := by
    have htop : (⊤ : IntermediateField L E) ≤ η.fieldRange.comap E.val := by
      rw [← separableClosure.adjoin_eq_of_isAlgebraic_of_isSeparable (F := k) E,
        IntermediateField.adjoin_le_iff]
      intro a ha
      let x : F := ⟨μ ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩⟩
      refine ⟨(Spec.preimage b).hom x, ?_⟩
      have he : Spec.preimage b ≫ Spec.preimage v = CommRingCat.ofHom (algebraMap F Ω) := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, hb]
      exact congrArg (fun w => CommRingCat.Hom.hom w x) he
    exact fun x hx => htop (show (⟨x, hx⟩ : E) ∈ (⊤ : IntermediateField L E) from trivial)
  let ι := η.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion hE)
  have hι : v ≫ Spec.map (CommRingCat.ofHom ι.toRingHom) = Spec.algebraMap E Ω := by
    rw [← Spec.map_preimage v, ← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact congrArg Subtype.val
      (η.equivFieldRange.apply_symm_apply (IntermediateField.inclusion hE x))
  exact ⟨Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ u, by rw [← Category.assoc, hι, hu]⟩

/-- For a purely inseparable extension L/K and an étale map Spec V → Spec K
of field spectra, the fibre product with Spec L is a field spectrum. The
homeomorphism of `PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable`
gives the one point, and étaleness over L supplies reducedness. -/
theorem pureComponentSpec {K V : Type} [Field K] [Field V] [Algebra K L]
    [IsPurelyInseparable K L] (a : Spec (.of V) ⟶ Spec (.of K)) [Etale a] :
    ∃ (H : Type) (_ : Field H), Nonempty (Spec (.of H) ≅ pullback a (Spec.algebraMap K L)) := by
  obtain ⟨r, rfl⟩ := Spec.map_surjective a
  let : Algebra K V := r.hom.toAlgebra
  have : Algebra.Etale K V := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp (inferInstanceAs (Etale (Spec.map r))))
  have := Algebra.FormallyUnramified.isReduced_of_field L (L ⊗[K] V)
  have : IsReduced (V ⊗[K] L) :=
    isReduced_of_injective _ (Algebra.TensorProduct.comm K V L).injective
  have h : IsField (V ⊗[K] L) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp
      (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable K L V).injective.subsingleton
  exact ⟨V ⊗[K] L, h.toField, ⟨(pullbackSpecIso K V L).symm⟩⟩

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
