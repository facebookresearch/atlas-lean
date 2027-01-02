/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveBundleDegree
public import MathlibExt.AlgebraicGeometry.Modules.SectionsVanishingAtAllOrders
public import MathlibExt.AlgebraicGeometry.SmoothComponents
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundleOfSections

import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# Coherent subsheaves of vector bundles on smooth curves

On a smooth integral curve over a field, a coherent sheaf of modules that embeds in a vector
bundle is a vector bundle.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CoherentClosure

universe u

-- A regular local domain of dimension at most one is a principal ideal ring.
private theorem isPrincipalIdealRing_of_isRegularLocalRing {A : Type*} [CommRing A] [IsDomain A]
    [IsRegularLocalRing A] (h : ringKrullDim A ≤ 1) : IsPrincipalIdealRing A := by
  have hreg : (Submodule.spanFinrank (IsLocalRing.maximalIdeal A) : WithBot ℕ∞) = ringKrullDim A :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have h1 : Submodule.spanFinrank (IsLocalRing.maximalIdeal A) ≤ 1 := by
    rw [← hreg] at h
    exact_mod_cast h
  have hfg : Submodule.FG (IsLocalRing.maximalIdeal A) := IsNoetherian.noetherian _
  have hp : (IsLocalRing.maximalIdeal A).IsPrincipal := by
    obtain ⟨a, ha⟩ := (Set.ncard_le_one_iff_subset_singleton
      (Submodule.FG.finite_generators hfg)).mp ((Submodule.FG.generators_ncard hfg).trans_le h1)
    rcases Set.subset_singleton_iff_eq.mp ha with h0 | h0
    · exact ⟨0, by rw [← Submodule.span_generators (IsLocalRing.maximalIdeal A), h0]; simp⟩
    · exact ⟨a, by rw [← h0]; exact (Submodule.span_generators _).symm⟩
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain A).out 5 1).mp hp

-- A finite torsion-free module over a noetherian domain whose localizations at maximal ideals are
-- principal ideal rings is projective.
theorem projective_of_isPrincipalIdealRing_localization {A M : Type u} [CommRing A] [IsDomain A]
    [IsNoetherianRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    [Module.IsTorsionFree A M]
    (h : ∀ (I : Ideal A) [I.IsMaximal], IsPrincipalIdealRing (Localization.AtPrime I)) :
    Module.Projective A M := by
  have : Module.FinitePresentation A M := Module.finitePresentation_of_finite A M
  refine Module.projective_of_localization_maximal fun I hI ↦ ?_
  have := h I
  have : Module.Finite (Localization.AtPrime I) (LocalizedModule I.primeCompl M) :=
    Module.Finite.of_isLocalizedModule I.primeCompl (Rₚ := Localization.AtPrime I)
      (LocalizedModule.mkLinearMap I.primeCompl M)
  infer_instance

-- On a smooth scheme of dimension at most one over a field, the sections of an affine open
-- whose ring of sections is a domain localize to principal ideal rings at maximal ideals.
theorem isPrincipalIdealRing_localization_sections {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f] (hX : topologicalKrullDim X ≤ 1)
    {U : X.Opens} (hU : IsAffineOpen U) [IsDomain Γ(X, U)] (I : Ideal Γ(X, U)) [I.IsMaximal] :
    IsPrincipalIdealRing (Localization.AtPrime I) := by
  let p : PrimeSpectrum Γ(X, U) := ⟨I, inferInstance⟩
  let x : X := hU.fromSpec p
  have hx : x ∈ U := by
    have : x ∈ hU.fromSpec.opensRange := ⟨p, rfl⟩
    rwa [hU.opensRange_fromSpec] at this
  have hreg : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth f x
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : U)
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) I := hU.isLocalization_stalk' p hx
  have hdim : ringKrullDim (Localization.AtPrime I) ≤ 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (hU.fromSpec.isOpenEmbedding.isInducing.comp
      (PrimeSpectrum.localization_comap_isInducing (Localization.AtPrime I)
        I.primeCompl)).topologicalKrullDim_le.trans hX
  let e : X.presheaf.stalk x ≃+* Localization.AtPrime I :=
    (IsLocalization.algEquiv I.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime I)).toRingEquiv
  have : IsRegularLocalRing (Localization.AtPrime I) := IsRegularLocalRing.of_ringEquiv e
  exact isPrincipalIdealRing_of_isRegularLocalRing hdim

-- On an integral scheme, a section of a vector bundle killed by a nonzero function is zero.
theorem vb_eq_zero_of_smul_eq_zero {X : Scheme.{u}} [IsIntegral X] {E : X.Modules}
    {r : ℕ} (hE : IsVectorBundle E r) {U : X.Opens} {a : Γ(X, U)} (ha : a ≠ 0) {m : Γ(E, U)}
    (h : a • m = 0) : m = 0 := by
  by_cases hU : Nonempty U
  · obtain ⟨x, hx⟩ := hU
    obtain ⟨V, hxV, e, he⟩ := hE.exists_basis x
    obtain ⟨b, -⟩ := he (U ⊓ V) inf_le_right
    let i : U ⊓ V ⟶ U := homOfLE inf_le_left
    have : Nonempty ((U ⊓ V : X.Opens) : Scheme.{u}) := ⟨⟨x, hx, hxV⟩⟩
    have ha' : X.presheaf.map i.op a ≠ 0 := fun h0 ↦
      ha (map_injective_of_isIntegral X i (h0.trans (map_zero _).symm))
    have h1 : X.presheaf.map i.op a • E.presheaf.map i.op m = 0 := by
      rw [← Scheme.Modules.map_smul, h, map_zero]
    have h2 : E.presheaf.map i.op m = 0 := by
      apply b.repr.injective
      ext j
      have h3 := congrArg (fun t ↦ b.repr t j) h1
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_zero, Finsupp.zero_apply,
        mul_eq_zero] at h3
      simpa using h3.resolve_left ha'
    refine Scheme.Modules.eq_zero_of_germ_eq_zero hE m hx ?_
    rw [← TopCat.Presheaf.germ_res_apply E.presheaf i x ⟨hx, hxV⟩, h2, map_zero]
  · refine TopCat.Presheaf.section_ext (⟨E.presheaf, E.isSheaf⟩ : TopCat.Sheaf Ab.{u} X) U _ _
      fun x hx ↦ absurd ⟨⟨x, hx⟩⟩ hU

/-- **Subsheaves of vector bundles on smooth curves.** On a smooth integral scheme of dimension at
most one over a field, a coherent sheaf of modules that embeds in a vector bundle is a vector
bundle. -/
theorem _root_.MathlibExt.AlgebraicGeometry.CurveVectorBundles.exists_isVectorBundle_of_mono
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of k)) [Smooth f] (hX : topologicalKrullDim X ≤ 1) {F E : X.Modules} {r : ℕ}
    (hE : IsVectorBundle E r) (hF : Coh F) (i : F ⟶ E) [Mono i] : ∃ s, IsVectorBundle F s := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  refine exists_isVectorBundle_of_projective F hF.1.isQuasicoherent hF.2 fun U hU ↦ ?_
  by_cases hne : Nonempty U
  · have : IsDomain Γ(X, U) := inferInstance
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have := hF.2 U hU
    have : Module.IsTorsionFree Γ(X, U) Γ(F, U) := by
      refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun a m h ↦
        or_iff_not_imp_left.mpr fun ha ↦ ?_
      apply SectionExt.injective_app_of_mono i U
      rw [map_zero]
      refine vb_eq_zero_of_smul_eq_zero hE ha ?_
      rw [← Scheme.Modules.Hom.app_smul, h, map_zero]
    exact projective_of_isPrincipalIdealRing_localization fun I _ ↦
      isPrincipalIdealRing_localization_sections f hX hU I
  · have hs : Subsingleton Γ(X, U) := by
      have hb : U = ⊥ := by
        ext x
        exact ⟨fun hx ↦ absurd ⟨⟨x, hx⟩⟩ hne, fun hx ↦ hx.elim⟩
      subst hb
      exact CommRingCat.subsingleton_of_isTerminal X.sheaf.isTerminalOfEmpty
    have : Subsingleton Γ(F, U) := Module.subsingleton Γ(X, U) _
    infer_instance

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
