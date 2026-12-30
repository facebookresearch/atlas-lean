/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.NisnevichResidueFieldModels
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSubsheafDegree
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.StableBundleEndomorphisms
public import MathlibExt.AlgebraicGeometry.SphericalTwists.CoherentClosure
public import MathlibExt.AlgebraicGeometry.SchemeModulesEpi

@[expose] public noncomputable section

/-!
# The residue skyscraper and the ideal line bundle of a closed point
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

variable {X : Scheme.{u}} (x : X)

-- The skyscraper module of a point: the pushforward of the structure module of the spectrum of
-- the residue field.
def residueSkyscraper : X.Modules :=
  (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
    (structureModule (Spec (X.residueField x)))

variable {x}

-- An open missing the point pulls back to the empty open of its residue spectrum.
theorem preimage_fromSpecResidueField_eq_bot {U : X.Opens} (hx : x ∉ U) :
    X.fromSpecResidueField x ⁻¹ᵁ U = ⊥ := by
  ext s
  simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  change X.fromSpecResidueField x s ∉ U
  rw [Scheme.fromSpecResidueField_apply]
  exact hx

-- Sections of a scheme over the empty open set form a subsingleton.
private theorem subsingleton_sections_bot (Y : Scheme.{u}) : Subsingleton Γ(Y, ⊥) :=
  CommRingCat.subsingleton_of_isTerminal Y.sheaf.isTerminalOfEmpty

-- The sections of the skyscraper module away from the point vanish.
theorem subsingleton_residueSkyscraper {U : X.Opens} (hx : x ∉ U) :
    Subsingleton Γ(residueSkyscraper x, U) := by
  change Subsingleton Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ U)
  rw [preimage_fromSpecResidueField_eq_bot hx]
  exact subsingleton_sections_bot _

variable (x) in
-- Evaluation at `x` from the structure sheaf to the skyscraper module. This is
-- `RationalResolution.structureUnit (X.fromSpecResidueField x)`.
def evalResidue : structureModule X ⟶ residueSkyscraper x :=
  SheafOfModules.unitToPushforwardObjUnit (X.fromSpecResidueField x).toRingCatSheafHom

-- Section formula for evaluation in the residue skyscraper.
theorem evalResidue_app (U : X.Opens) (a : Γ(X, U)) :
    (evalResidue x).app U a = (X.fromSpecResidueField x).app U a := rfl

-- At a closed point of a scheme locally of finite type over an algebraically closed field, the
-- evaluation map is surjective on the sections over every open set containing the point.
theorem surjective_evalResidue_app {k : Type u} [Field k] [IsAlgClosed k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hx : IsClosed ({x} : Set X)) {U : X.Opens}
    (hxU : x ∈ U) : Function.Surjective ((evalResidue x).app U) := by
  let i := X.fromSpecResidueField x
  have hU : i ⁻¹ᵁ U = ⊤ := Scheme.fromSpecResidueField_preimage_eq_top x hxU
  have hcomp : i ≫ f = Spec.map (residueFieldIsoBase f x hx).inv :=
    (SpecMap_residueFieldIsoBase_inv f x hx).symm
  have hbij : Function.Bijective (globalScalarMap (i ≫ f)) := by
    rw [hcomp]
    unfold globalScalarMap
    rw [← Scheme.ΓSpecIso_inv_naturality]
    exact ConcreteCategory.bijective_of_isIso _
  intro s
  let s' : Γ(Spec (X.residueField x), i ⁻¹ᵁ U) := s
  let s0 : Γ(Spec (X.residueField x), ⊤) :=
    (Spec (X.residueField x)).presheaf.map (homOfLE (hU ▸ le_rfl : ⊤ ≤ i ⁻¹ᵁ U)).op s'
  obtain ⟨c, hc⟩ := hbij.2 s0
  refine ⟨X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (globalScalarMap f c), ?_⟩
  rw [evalResidue_app]
  change i.app U (X.presheaf.map _ (globalScalarMap f c)) = s'
  have h1 := ConcreteCategory.congr_hom (i.naturality (homOfLE (le_top : U ≤ ⊤)).op)
    (globalScalarMap f c)
  rw [CategoryTheory.comp_apply, CategoryTheory.comp_apply] at h1
  rw [h1]
  have h2 : i.app ⊤ (globalScalarMap f c) = s0 := by
    rw [← hc, CurveCohomologyCalculus.globalScalarMap_comp]
    rfl
  erw [h2]
  change (Spec (X.residueField x)).presheaf.map _ ((Spec (X.residueField x)).presheaf.map _ s') = s'
  erw [← CategoryTheory.comp_apply, ← Functor.map_comp]
  exact (congrArg (fun φ ↦ (Spec (X.residueField x)).presheaf.map φ s')
    (Subsingleton.elim _ (𝟙 _))).trans (by simp)

-- At a closed point of a scheme locally of finite type over an algebraically closed field, the
-- evaluation map is an epimorphism.
private theorem epi_evalResidue {k : Type u} [Field k] [IsAlgClosed k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hx : IsClosed ({x} : Set X)) :
    Epi (evalResidue x) := by
  rw [Scheme.Modules.Hom.epi_iff_locallySurjective]
  intro U s z hz
  refine ⟨U, le_rfl, hz, ?_⟩
  by_cases hxU : x ∈ U
  · obtain ⟨a, ha⟩ := surjective_evalResidue_app f hx hxU
      ((residueSkyscraper x).presheaf.map (homOfLE (le_refl U)).op s)
    exact ⟨a, ha⟩
  · have := subsingleton_residueSkyscraper hxU
    exact ⟨0, Subsingleton.elim _ _⟩

-- At a closed point of a scheme locally of finite type over an algebraically closed field `k`,
-- the global sections of the skyscraper module form a `k`-vector space of dimension one.
private theorem finrank_cohomology_zero_residueSkyscraper {k : Type u} [Field k] [IsAlgClosed k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hx : IsClosed ({x} : Set X)) :
    Module.finrank k (cohomology f (residueSkyscraper x) 0) = 1 := by
  let i := X.fromSpecResidueField x
  have hcomp : i ≫ f = Spec.map (residueFieldIsoBase f x hx).inv :=
    (SpecMap_residueFieldIsoBase_inv f x hx).symm
  have hbij : Function.Bijective (globalScalarMap (i ≫ f)) := by
    rw [hcomp]
    unfold globalScalarMap
    rw [← Scheme.ΓSpecIso_inv_naturality]
    exact ConcreteCategory.bijective_of_isIso _
  rw [((sectionsFunctor f).rightDerivedZeroIsoSelf.app _).toLinearEquiv.finrank_eq]
  let g : k →ₗ[k] (sectionsFunctor f).obj (residueSkyscraper x) :=
    { toFun := fun c ↦ (show Γ(Spec (X.residueField x), i ⁻¹ᵁ ⊤) from globalScalarMap (i ≫ f) c)
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun a b ↦ by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, CurveCohomologyCalculus.globalScalarMap_comp]
        rfl }
  have hg : Function.Bijective g := hbij
  rw [← (LinearEquiv.ofBijective g hg).finrank_eq, Module.finrank_self]

open MathlibExt.AlgebraicGeometry.CoherentClosure MathlibExt.AlgebraicGeometry.AffineVanishing in
-- The skyscraper module is quasi-coherent.
private theorem QC_residueSkyscraper : QC (residueSkyscraper x) := by
  intro U hU
  let j := hU.fromSpec
  let i := X.fromSpecResidueField x
  by_cases hxU : x ∈ U
  · have hr : Set.range i.base ⊆ Set.range j.base := by
      rintro _ ⟨s, rfl⟩
      rw [IsAffineOpen.range_fromSpec]
      change i s ∈ U
      rw [Scheme.fromSpecResidueField_apply]
      exact hxU
    let i' := IsOpenImmersion.lift j i hr
    have hi : i' ≫ j = i := IsOpenImmersion.lift_fac _ _ _
    let φ := Spec.preimage i'
    have hφ : Spec.map φ = i' := Spec.map_preimage _
    have e : (Scheme.Modules.restrictFunctor j).obj (residueSkyscraper x) ≅
        (Scheme.Modules.pushforward (Spec.map φ)).obj
          (structureModule (Spec (X.residueField x))) :=
      (Scheme.Modules.restrictFunctor j).mapIso
          (eqToIso (congrArg (fun g ↦ (Scheme.Modules.pushforward g).obj
            (structureModule (Spec (X.residueField x)))) hi.symm) ≪≫
          ((Scheme.Modules.pushforwardComp i' j).app _).symm) ≪≫
        (Scheme.Modules.restrictFunctorAdjCounitIso j).app _ ≪≫
        eqToIso (congrArg (fun g ↦ (Scheme.Modules.pushforward g).obj
          (structureModule (Spec (X.residueField x)))) hφ.symm)
    have h1 : IsIso ((Scheme.Modules.pushforward (Spec.map φ)).obj
        (structureModule (Spec (X.residueField x)))).fromTildeΓ :=
      isIso_fromTildeΓ_pushforward φ _
    exact (tilde.functor _).essImage.prop_of_iso e.symm (isIso_fromTildeΓ_iff.mp h1)
  · have hz : IsZero ((Scheme.Modules.restrictFunctor j).obj (residueSkyscraper x)) := by
      rw [IsZero.iff_id_eq_zero]
      ext V t
      have : Subsingleton Γ(residueSkyscraper x, j ''ᵁ V) :=
        subsingleton_residueSkyscraper fun h ↦ hxU (by
          have := j.image_le_opensRange V h
          rwa [IsAffineOpen.opensRange_fromSpec] at this)
      exact @Subsingleton.elim Γ(residueSkyscraper x, j ''ᵁ V) this _ _
    have hz' : IsZero ((tilde.functor Γ(X, U)).obj (ModuleCat.of Γ(X, U) PUnit)) :=
      Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)
    exact (tilde.functor _).essImage.prop_of_iso (hz'.iso hz) ⟨_, ⟨Iso.refl _⟩⟩

open MathlibExt.AlgebraicGeometry.CoherentClosure in
-- At a closed point of a scheme locally of finite type over an algebraically closed field, the
-- skyscraper module is coherent.
private theorem Coh_residueSkyscraper {k : Type u} [Field k] [IsAlgClosed k]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (hx : IsClosed ({x} : Set X)) :
    Coh (residueSkyscraper x) := by
  refine ⟨QC_residueSkyscraper, fun U hU ↦ ?_⟩
  have : Module.Finite Γ(X, U) Γ(structureModule X, U) :=
    inferInstanceAs (Module.Finite Γ(X, U) Γ(X, U))
  by_cases hxU : x ∈ U
  · exact Module.Finite.of_surjective (appLin (evalResidue x) U)
      (surjective_evalResidue_app f hx hxU)
  · have := subsingleton_residueSkyscraper hxU
    exact Module.Finite.of_surjective (appLin (evalResidue x) U)
      fun t ↦ ⟨0, Subsingleton.elim _ _⟩

variable (x) in
-- The ideal sheaf `O(-x)` of a point: the kernel of the evaluation map.
def pointIdeal : X.Modules := kernel (evalResidue x)

variable (x) in
-- The inclusion of `O(-x)` in the structure sheaf.
def pointIdealι : pointIdeal x ⟶ structureModule X := kernel.ι _

-- The inclusion of the point ideal is monic.
instance monoPointIdealι : Mono (pointIdealι x) := inferInstanceAs (Mono (kernel.ι _))

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] (f : X ⟶ Spec (.of k))
  [IsProperCurve f] [SmoothOfRelativeDimension 1 f]

omit [IsAlgClosed k] [IsIntegral X] [IsProperCurve f] [SmoothOfRelativeDimension 1 f] in
-- The structure sheaf is a vector bundle of rank one.
private theorem isVectorBundle_structureModule : IsVectorBundle (structureModule X) 1 :=
  (isVectorBundle_one_iff _).mpr (isLineBundle_structureModule X)

include f in
-- At a closed point of a smooth integral proper curve over an algebraically closed field,
-- `O(-x)` is a line bundle.
theorem isVectorBundle_pointIdeal (hx : IsClosed ({x} : Set X)) :
    IsVectorBundle (pointIdeal x) 1 := by
  have hX : topologicalKrullDim X ≤ 1 := (IsProperCurve.topologicalKrullDim_eq_one f).le
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hO := isVectorBundle_structureModule (X := X)
  have hK : CoherentClosure.Coh (pointIdeal x) :=
    CoherentClosure.Coh.kernel _ (bundleCoh hO) (Coh_residueSkyscraper f hx)
  obtain ⟨s, hs⟩ := exists_isVectorBundle_of_mono f hX hO hK (pointIdealι x)
  let W : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hne : (W : Set X).Nonempty := by
    by_contra h
    have h' : ∀ y : X, y = x := fun y ↦ by
      by_contra hy
      exact h ⟨y, hy⟩
    have : Subsingleton X := ⟨fun a b ↦ (h' a).trans (h' b).symm⟩
    have h0 := topologicalKrullDim_zero_of_discreteTopology X
    rw [IsProperCurve.topologicalKrullDim_eq_one f] at h0
    exact (not_le.mpr zero_lt_one) h0
  have hS : (ShortComplex.mk (pointIdealι x) (evalResidue x) (kernel.condition _)).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
      mono_f := inferInstanceAs (Mono (kernel.ι _))
      epi_g := epi_evalResidue f hx }
  have hW : ∀ W' ≤ W, Function.Bijective ((pointIdealι x).app W') := by
    intro W' hW'
    refine ⟨SectionExt.injective_app_of_mono _ W', fun t ↦ ?_⟩
    have : Subsingleton Γ(residueSkyscraper x, W') :=
      subsingleton_residueSkyscraper fun h ↦ hW' h rfl
    exact Scheme.Modules.exists_app_eq_of_shortExact hS W' t (Subsingleton.elim _ _)
  rw [rank_eq_of_bijective_app hs hO (pointIdealι x) hne hW] at hs
  exact hs

include f in
-- At a closed point of a smooth integral proper curve over an algebraically closed field,
-- `O(-x)` has degree `-1`.
theorem bundleDegree_pointIdeal (hx : IsClosed ({x} : Set X)) :
    bundleDegree f (pointIdeal x) 1 (isVectorBundle_pointIdeal f hx) = -1 := by
  have hO := isVectorBundle_structureModule (X := X)
  obtain ⟨-, h⟩ := bundleDegree_eq_add_finrank_cokernel f (isVectorBundle_pointIdeal f hx) hO
    (pointIdealι x)
  have : Epi (evalResidue x) := epi_evalResidue f hx
  let e : cokernel (pointIdealι x) ≅ residueSkyscraper x :=
    IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel (evalResidue x)))
  have h1 : Module.finrank k (cohomology f (cokernel (pointIdealι x)) 0) = 1 := by
    rw [(((sectionsFunctor f).rightDerived 0).mapIso e).toLinearEquiv.finrank_eq]
    exact finrank_cohomology_zero_residueSkyscraper f hx
  have h2 : bundleDegree f (structureModule X) 1 hO = 0 := by
    rw [bundleDegree_eq_degree f _ hO (isLineBundle_structureModule X), degree_structureModule]
  rw [h1, h2] at h
  push_cast at h
  linarith

end Curve

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
