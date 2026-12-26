/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.ArtinSmoothness
public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TwoSurfaceParameters
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.RingHom.Surjective
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Passing from rational points to smoothness

Localize a polynomial presentation to apply the finite lifting criterion
at each rational point. The dimension of point derivations determines
the rank of differentials on a standard smooth principal open. Over an
algebraically closed field these opens cover the spectrum.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes

open Algebra _root_.AlgebraicGeometry

universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- Lifts extend uniquely across a localization by `IsLocalization.liftAlgHom`
since surjections from local rings to nonzero rings reflect units. -/
private lemma lifts_localization (h : LiftsArtin k A) (U : Submonoid A) :
    LiftsArtin k (Localization U) := by
  intro R B _ _ _ _ _ _ _ _ q hq hn a
  let f := IsScalarTower.toAlgHom k A (Localization U)
  obtain ⟨b, hb⟩ := h q hq hn (a.comp f)
  have := IsLocalHom.of_surjective q.toRingHom hq
  have hu (x : U) : IsUnit (b x.val) := by
    apply isUnit_of_map_unit q.toRingHom
    change IsUnit ((q.comp b) x.val)
    rw [hb]
    exact (IsLocalization.map_units (Localization U) x).map a
  refine ⟨IsLocalization.liftAlgHom (M := U) (f := b) hu, IsLocalization.algHom_ext U ?_⟩
  apply AlgHom.ext
  intro z
  change q (IsLocalization.lift hu (algebraMap A (Localization U) z)) = (a.comp f) z
  rw [IsLocalization.lift_eq, ← hb]
  rfl

variable [Algebra.FiniteType k A]

/-- Localize a polynomial presentation at a rational point, using
`RingHom.surjective_localRingHom_of_surjective` and the formally étale
base change of Kähler differentials to apply `LiftsArtin.formallySmooth`. -/
private lemma smooth_at_point (h : LiftsArtin k A) (m : Ideal A) [m.IsPrime]
    (e : A →ₐ[k] k) (he : RingHom.ker e.toRingHom = m) : IsSmoothAt k m := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType k A)
  let Q := MvPolynomial (Fin n) k
  let p := m.comap f.toRingHom
  let P := Localization.AtPrime p
  let S := Localization.AtPrime m
  let g : P →ₐ[k] S :=
    { Localization.localRingHom p m f.toRingHom rfl with
      commutes' := fun r ↦ by
        rw [IsScalarTower.algebraMap_apply k Q P, IsScalarTower.algebraMap_apply k A S]
        exact (Localization.localRingHom_to_map p m f.toRingHom rfl (algebraMap k Q r)).trans
          (congrArg (algebraMap A S) (f.commutes r)) }
  have hg : Function.Surjective g := RingHom.surjective_localRingHom_of_surjective _ hf m
  let e' : S →ₐ[k] k := IsLocalization.liftAlgHom (M := m.primeCompl) (f := e) fun x ↦
    isUnit_iff_ne_zero.mpr fun hx ↦ x.property (he ▸ (show x.val ∈ RingHom.ker e.toRingHom from hx))
  have : FormallyEtale Q P := .of_isLocalization p.primeCompl
  have : FormallySmooth k P := .comp _ Q _
  have : Module.Free P Ω[P⁄k] :=
    .of_equiv (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k Q P)
  exact (lifts_localization h m.primeCompl).formallySmooth e' g hg

/-- For a finite type algebra over an algebraically closed field, lifting
across finite local nilpotent surjections and tangent dimension `d` at
every rational point imply smoothness of relative dimension `d` on the
spectrum. Use `IsSmoothAt.exists_notMem_isStandardSmooth` and
`rank_kaehler_of_away` at the maximal ideals. -/
lemma LiftsArtin.smoothOfRelativeDimension [IsAlgClosed k] (h : LiftsArtin k A) (d : ℕ)
    (ht : ∀ e : A →ₐ[k] k, Module.finrank k (PointDerivations k A e k) = d) :
    SmoothOfRelativeDimension d (Spec.algebraMap k A) := by
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension d)
    (φ := CommRingCat.ofHom (algebraMap k A))).mpr
  change RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d) (algebraMap k A)
  rw [RingHom.locally_iff_span_eq_top]
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨e, he⟩ := exists_point_of_maximal (k := k) m
  have := smooth_at_point h m e he
  obtain ⟨s, hs, hsm⟩ := IsSmoothAt.exists_notMem_isStandardSmooth k m
  have hse : e s ≠ 0 := fun hz ↦ hs (he ▸ (show s ∈ RingHom.ker e.toRingHom from hz))
  have : Nontrivial (Localization.Away s) :=
    RingHom.domain_nontrivial (IsLocalization.Away.lift s (g := e.toRingHom)
      (isUnit_iff_ne_zero.mpr hse))
  apply hs
  apply hle
  apply Ideal.subset_span
  change RingHom.IsStandardSmoothOfRelativeDimension d
    ((algebraMap A (Localization.Away s)).comp (algebraMap k A))
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap,
    IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth, rank_kaehler_of_away e s hse, ht]

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes
