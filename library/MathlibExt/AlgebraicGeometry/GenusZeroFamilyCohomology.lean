/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.MarkedCurveStabilization
public import MathlibExt.AlgebraicGeometry.Modules.LocalRetract
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

import MathlibExt.AlgebraicGeometry.AffineCoverOffPoint
import MathlibExt.AlgebraicGeometry.CurveAdeles.StructureSheaf
import MathlibExt.AlgebraicGeometry.Modules.CechBaseChange
import MathlibExt.AlgebraicGeometry.Modules.CechCohomologyOne
import MathlibExt.AlgebraicGeometry.NodalCurveReduced
import MathlibExt.AlgebraicGeometry.SphericalTwists.FlatBaseChange
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Cohomology of families of nodal curves of genus zero

Let `π : C ⟶ S` be a flat proper family of nodal curves of genus zero over a scheme
(`MarkedCurveStabilization.MarkedFamily`) and `J` a quasi-coherent sheaf of modules on `S`. For an
affine open subset `V` of `S` with Noetherian ring of functions, this file proves that the Čech
classes of degree one of `π^* J` vanish for the finite open covers of `π⁻¹(V)` such that the
intersections of at most three members are affine.

If `S` is Noetherian, it also proves that `R¹π_* M = 0` for a sheaf of modules `M` on `C` that is,
over each member of an open cover of `C`, a retract of a finite power of `π^* J` by morphisms
`π^* J ⟶ M` defined on `C`, provided that for every point `t` of `S` some member of the cover
contains all the points of the fibre over `t` except at most one.

## Main results

In the namespace `MathlibExt.AlgebraicGeometry.MarkedCurveStabilization`:

* `MarkedFamily.isZero_cohomology_one_structureModule`: `H¹(𝒪) = 0` on the geometric fibres.
* `MarkedFamily.cechVanishes_pullback`: the vanishing of Čech classes of degree one of `π^* J`.
* `MarkedFamily.isZero_rightDerived_one_of_isRetractOn`: the vanishing of `R¹π_* M`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

namespace MathlibExt.AlgebraicGeometry.MarkedCurveStabilization

variable {S : Scheme.{u}} {n : ℕ} (C : MarkedFamily S n 0)

/-- On a geometric fibre of a family of nodal curves of genus zero, `H¹(𝒪) = 0`. -/
theorem MarkedFamily.isZero_cohomology_one_structureModule {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (p : Spec (.of Ω) ⟶ S) :
    IsZero (cohomology (fiberCurve C.π p).hom (structureModule (fiberCurve C.π p).left) 1) := by
  obtain ⟨-, hnodal, hcurve, hconst, hgenus⟩ := C.fibers Ω p
  have hred : IsReduced (fiberCurve C.π p).left := hnodal.isReduced
  have hnoeth : IsNoetherian (fiberCurve C.π p).left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (fiberCurve C.π p).hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (fiberCurve C.π p).hom }
  have hfin := CurveAdeles.finiteDimensional_cohomology_one_structureModule (fiberCurve C.π p).hom
    (IsProperCurve.topologicalKrullDim_eq_one (f := (fiberCurve C.π p).hom)).le
  have h0 : Module.finrank Ω (cohomology (fiberCurve C.π p).hom
    (structureModule (fiberCurve C.π p).left) 1) = 0 := hgenus
  have := Module.finrank_zero_iff.mp h0
  exact ModuleCat.isZero_of_subsingleton _

section Family

open Scheme.Modules

variable {V : S.Opens} {K : Type u} [Field K] [Algebra Γ(S, V) K]

/-- The morphism from the spectrum of a field `K` to `S` given by a homomorphism to `K` from the
functions on an affine open subset. -/
private noncomputable def fieldPoint (hV : IsAffineOpen V) (K : Type u) [Field K]
    [Algebra Γ(S, V) K] : Spec (.of K) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) K)) ≫ hV.fromSpec

private theorem top_le_fieldPoint_preimage (hV : IsAffineOpen V) :
    ⊤ ≤ fieldPoint hV K ⁻¹ᵁ V := by
  intro x _
  change hV.fromSpec _ ∈ V
  have h : hV.fromSpec (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, V) K)) x) ∈
      Set.range hV.fromSpec := ⟨_, rfl⟩
  rwa [hV.range_fromSpec] at h

private theorem algebraMap_eq_appLE (hV : IsAffineOpen V) (r : Γ(S, V)) :
    algebraMap Γ(S, V) K r = (Scheme.ΓSpecIso (.of K)).hom
      ((fieldPoint hV K).appLE V ⊤ (top_le_fieldPoint_preimage hV) r) := by
  let φ : Γ(S, V) ⟶ .of K := CommRingCat.ofHom (algebraMap Γ(S, V) K)
  have h1 : hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(S, V)).inv := by
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    exact (congrArg _ ((Spec Γ(S, V)).presheaf.map_id _)).trans (Category.comp_id _)
  have h2 : (fieldPoint hV K).appLE V ⊤ (top_le_fieldPoint_preimage hV) =
      φ ≫ (Scheme.ΓSpecIso (.of K)).inv := by
    rw [Scheme.ΓSpecIso_inv_naturality, ← h1]
    refine (Scheme.Hom.appLE_comp_appLE (Spec.map φ) hV.fromSpec V ⊤ ⊤ hV.fromSpec_preimage_self.ge
      le_rfl).symm.trans ?_
    exact congrArg (hV.fromSpec.appLE V ⊤ hV.fromSpec_preimage_self.ge ≫ ·)
      ((Spec.map φ).appLE_eq_app (U := ⊤))
  have h3 := congr($(h2 =≫ (Scheme.ΓSpecIso (.of K)).hom) r)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h3
  exact h3.symm

/-- Let `K` be an algebraically closed field that is an algebra over the functions on an affine open
subset `V` of `S`, and let `U` be a finite family of open subsets of `C` with union the inverse
image of `V`. There is a sheaf of modules on `C` whose sections over the inverse image of `V` are
`K`, whose sections over the affine open subsets `W` of this inverse image are `K ⊗ Γ(C, W)`, and
whose Čech 1-cocycles for `U` are coboundaries. -/
private theorem exists_coefficients_of_field [IsAlgClosed K] (hV : IsAffineOpen V)
    {ι : Type u} [Finite ι] {U : ι → C.X.Opens} (hUV : ⨆ i, U i = C.π ⁻¹ᵁ V) :
    ∃ (F : C.X.Modules) (β : K →ₗ[Γ(S, V)] SectionsOver C.π V F (le_refl (C.π ⁻¹ᵁ V))),
      Function.Bijective β ∧ F.CechVanishes U ∧ ∀ (W : C.X.Opens) (hW : W ≤ C.π ⁻¹ᵁ V),
        IsAffineOpen W → Function.Bijective (coefficientMap β hW) := by
  let q₀ : Spec (.of K) ⟶ S := fieldPoint hV K
  let g : pullback C.π q₀ ⟶ C.X := pullback.fst C.π q₀
  have H : IsPullback g (pullback.snd C.π q₀) C.π q₀ := IsPullback.of_hasPullback C.π q₀
  have htop : ⊤ ≤ g ⁻¹ᵁ C.π ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
    exact fun x _ ↦ top_le_fieldPoint_preimage hV trivial
  refine ⟨_, constantSections H (top_le_fieldPoint_preimage hV) (algebraMap_eq_appLE hV), ?_, ?_,
    fun W hW hW' ↦ bijective_coefficientMap_constantSections H _ _ hV hW hW'⟩
  · obtain ⟨-, -, -, hconst, -⟩ := C.fibers K q₀
    let i : g ⁻¹ᵁ C.π ⁻¹ᵁ V ⟶ ⊤ := homOfLE le_top
    have hi : IsIso i := ⟨homOfLE htop, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    have h1 : Function.Bijective ((pullback C.π q₀).presheaf.map i.op) :=
      ConcreteCategory.bijective_of_isIso _
    exact (AddEquiv.bijective (directImageSection g (C.π ⁻¹ᵁ V))).comp
      (h1.comp hconst.bijective)
  · rw [cechVanishes_pushforward_iff]
    refine cechVanishes_of_isZero_cohomology_one _ (C.isZero_cohomology_one_structureModule q₀) ?_
    have h5 : ⨆ i, g ⁻¹ᵁ U i = g ⁻¹ᵁ C.π ⁻¹ᵁ V := by rw [← hUV, Scheme.Hom.preimage_iSup]
    exact h5.trans (top_unique htop)

/-- Let `C` be a family of nodal curves of genus zero over a scheme `S`, let `V` be an affine open
subset of `S` whose ring of functions is Noetherian, and let `U` be a finite family of open subsets
of `C` with union the inverse image of `V`, such that the intersections of at most three members of
`U` are affine. Then every Čech 1-cocycle for `U` of the pullback of a quasi-coherent sheaf of
modules on `S` is a coboundary. -/
theorem MarkedFamily.cechVanishes_pullback (hV : IsAffineOpen V) [IsNoetherianRing Γ(S, V)]
    {ι : Type u} [Finite ι] {U : ι → C.X.Opens} (hUV : ⨆ i, U i = C.π ⁻¹ᵁ V)
    (h₁ : ∀ i, IsAffineOpen (U i)) (h₂ : ∀ i j, IsAffineOpen (U i ⊓ U j))
    (h₃ : ∀ i j k, IsAffineOpen (U i ⊓ U j ⊓ U k)) (J : S.Modules)
    (hJ : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) J) :
    ((Scheme.Modules.pullback C.π).obj J).CechVanishes U := by
  have := C.flat
  refine cechVanishes_of_forall_residueField C.π hV hUV h₁ h₂ h₃ (fun p ↦ ?_)
    (pullbackSections C.π V J) fun W hW hW' ↦
      bijective_coefficientMap_pullbackSections C.π hJ hV hW hW'
  obtain ⟨F, β, h⟩ := exists_coefficients_of_field C (K := AlgebraicClosure p.asIdeal.ResidueField)
    hV hUV
  exact ⟨AlgebraicClosure p.asIdeal.ResidueField, inferInstance, inferInstance, inferInstance,
    inferInstance, F, β, h⟩

open MathlibExt.AlgebraicGeometry.SectionExt (injSC injSC_shortExact) in
/-- Let `π : C ⟶ S` be a family of nodal curves of genus zero over a Noetherian scheme `S`, `J` a
quasi-coherent sheaf of modules on `S` and `M` a sheaf of modules on `C` that is, over each member
of an open cover `U` of `C`, a retract of a finite power of `π^* J` by morphisms `π^* J ⟶ M` defined
on `C` (`IsRetractOn`). If for every point `t` of `S` some member of `U` contains all the points of
the fibre over `t` except at most one, then `R¹π_* M = 0`. -/
theorem MarkedFamily.isZero_rightDerived_one_of_isRetractOn [IsNoetherian S] (J : S.Modules)
    (hJ : SheafOfModules.IsQuasicoherent (R := S.ringCatSheaf) J) (M : C.X.Modules) {B : Type*}
    (U : B → C.X.Opens) (hU : ∀ x, ∃ b, x ∈ U b)
    (hM : ∀ b, IsRetractOn ((Scheme.Modules.pullback C.π).obj J) M (U b))
    (hfib : ∀ t, ∃ b, {x : C.X | C.π x = t ∧ x ∉ U b}.Subsingleton) :
    IsZero (((Scheme.Modules.pushforward C.π).rightDerived 1).obj M) := by
  have := C.proper
  have hnoeth : IsNoetherian C.X :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian C.π
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace C.π }
  have hS := injSC_shortExact M
  refine isZero_rightDerived_one_pushforward C.π hS fun V₀ t ht ↦ ?_
  obtain ⟨b₀, hb₀⟩ := hfib t
  obtain ⟨V, ι, W, hι, htV, hVV₀, hV, hWV, hW, hWU, hWU'⟩ :=
    exists_affine_cover_of_subsingleton_fibre_diff C.π ht U hU b₀ hb₀
  refine ⟨V, hVV₀, htV, ?_⟩
  have hle : ∀ i, W i ≤ C.π ⁻¹ᵁ V := fun i ↦ hWV ▸ le_iSup W i
  have hdiag : IsAffineHom (pullback.diagonal C.π) := inferInstance
  have hsep := isAffineHom_diagonal_iff.mp hdiag V hV
  have h₂ : ∀ i j, IsAffineOpen (W i ⊓ W j) := fun i j ↦ hsep _ (hle i) _ (hle j) (hW i) (hW j)
  have h₃ : ∀ i j k, IsAffineOpen (W i ⊓ W j ⊓ W k) := fun i j k ↦
    hsep _ (inf_le_left.trans (hle i)) _ (hle k) (h₂ i j) (hW k)
  have : IsNoetherianRing Γ(S, V) := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have hP := C.cechVanishes_pullback hV hWV hW h₂ h₃ J hJ
  refine surjective_app_of_cechVanishes hS hWV (fun i ↦ ?_) (hP.of_isRetractOn (hM b₀) hWU')
  obtain ⟨b, hb⟩ := hWU i
  exact surjective_app_of_isRetractOn hS (hM b) hb (hW i).isCompact
    (FlatBaseChange.acy_pullback C.π J hJ hV (hW i) (hle i) 1 le_rfl)

end Family

end MathlibExt.AlgebraicGeometry.MarkedCurveStabilization
