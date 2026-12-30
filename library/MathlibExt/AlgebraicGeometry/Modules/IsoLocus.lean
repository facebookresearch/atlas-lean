/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
public import MathlibExt.AlgebraicGeometry.LineBundleTaskContracts

import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
import MathlibExt.AlgebraicGeometry.Modules.CechOne
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import MathlibExt.AlgebraicGeometry.NativeTensorComparisons
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Tactic

/-!
# The locus where a morphism of sheaves of modules is an isomorphism

For a morphism `φ` of sheaves of modules on a scheme, this file defines the largest open subset over
which `φ` is an isomorphism, `AlgebraicGeometry.Scheme.Modules.isoLocus φ`. For a global section `s`
of an invertible sheaf `L`, regarded as a morphism `𝒪_X ⟶ L`, it is the open subset where `s` does
not vanish.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.IsIsoOn`: a morphism is an isomorphism over an open subset.
* `AlgebraicGeometry.Scheme.Modules.isoLocus`: the largest such open subset.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsIsoOn.pullback`: compatibility with pullbacks.
* `AlgebraicGeometry.Scheme.Modules.IsIsoOn.tensorMap`: compatibility with tensor products.
* `AlgebraicGeometry.Scheme.Modules.pullback_map_eq_zero_of_notMem_isoLocus`: a section of an
  invertible sheaf vanishes at the points outside its locus.
* `AlgebraicGeometry.Scheme.Modules.isoLocus_pullback_map_le`: the locus of the pullback of a
  section of an invertible sheaf lies over the locus of the section.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries (IsLineBundle structureModule)

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {M N : X.Modules}

/-- The condition that a morphism of sheaves of modules is an isomorphism over an open subset `U`:
it is bijective on the sections over every open subset of `U`. -/
@[expose] def IsIsoOn (φ : M ⟶ N) (U : X.Opens) : Prop :=
  ∀ V ≤ U, Function.Bijective (φ.app V)

variable {φ : M ⟶ N} {U : X.Opens}

/-- A morphism of sheaves of modules that is an isomorphism over an open subset is an isomorphism
over every smaller open subset. -/
theorem IsIsoOn.mono (h : IsIsoOn φ U) {V : X.Opens} (hVU : V ≤ U) : IsIsoOn φ V :=
  fun W hW ↦ h W (hW.trans hVU)

/-- A morphism of sheaves of modules that is an isomorphism over the members of a family of open
subsets is an isomorphism over their union. -/
theorem IsIsoOn.iSup {ι : Type u} {U : ι → X.Opens} (h : ∀ i, IsIsoOn φ (U i)) :
    IsIsoOn φ (⨆ i, U i) := by
  intro V hV
  have hcov : V ≤ ⨆ i, V ⊓ U i := by
    rw [← inf_iSup_eq]
    exact le_inf le_rfl hV
  constructor
  · refine fun s t hst ↦ M.eq_of_restr_eq (fun i ↦ V ⊓ U i) hcov (fun i ↦ inf_le_left) fun i ↦ ?_
    refine (h i _ inf_le_right).1 ?_
    rw [app_restr, app_restr, hst]
  · intro n
    choose m hm using fun i ↦ (h i (V ⊓ U i) inf_le_right).2 (N.restr inf_le_left n)
    obtain ⟨t, ht⟩ := M.exists_restr_eq (fun i ↦ V ⊓ U i) (fun i ↦ inf_le_left) hcov m fun i j ↦ by
      refine (h i _ (inf_le_left.trans inf_le_right)).1 ?_
      rw [app_restr, app_restr, hm, hm, restr_restr, restr_restr]
    refine ⟨t, N.eq_of_restr_eq (fun i ↦ V ⊓ U i) hcov (fun i ↦ inf_le_left) fun i ↦ ?_⟩
    rw [← app_restr, ht, hm]

/-- The largest open subset over which a morphism of sheaves of modules is an isomorphism. -/
noncomputable def isoLocus (φ : M ⟶ N) : X.Opens := ⨆ U : {U : X.Opens // IsIsoOn φ U}, U.1

/-- A morphism `φ` of sheaves of modules is an isomorphism over the open subset `isoLocus φ`. -/
theorem isIsoOn_isoLocus (φ : M ⟶ N) : IsIsoOn φ (isoLocus φ) :=
  IsIsoOn.iSup fun U : {U : X.Opens // IsIsoOn φ U} ↦ U.2

/-- An open subset is contained in `isoLocus φ` if and only if the morphism `φ` of sheaves of
modules is an isomorphism over it. -/
theorem le_isoLocus_iff : U ≤ isoLocus φ ↔ IsIsoOn φ U :=
  ⟨(isIsoOn_isoLocus φ).mono, fun h ↦ le_iSup (fun U : {U : X.Opens // IsIsoOn φ U} ↦ U.1) ⟨U, h⟩⟩

/-- Composition with an isomorphism `e` to the source of a morphism `φ` of sheaves of modules does
not change the largest open subset over which it is an isomorphism:
`isoLocus (e ≫ φ) = isoLocus φ`. -/
theorem isoLocus_comp_of_isIso_left {K : X.Modules} (e : K ⟶ M) [IsIso e] (φ : M ⟶ N) :
    isoLocus (e ≫ φ) = isoLocus φ := by
  have h : ∀ V, Function.Bijective ((e ≫ φ).app V) ↔ Function.Bijective (φ.app V) := fun V ↦
    Function.Bijective.of_comp_iff (φ.app V) (ConcreteCategory.bijective_of_isIso (e.app V))
  refine le_antisymm (le_isoLocus_iff.mpr fun V hV ↦ ?_) (le_isoLocus_iff.mpr fun V hV ↦ ?_)
  · exact (h V).mp (isIsoOn_isoLocus (e ≫ φ) V hV)
  · exact (h V).mpr (isIsoOn_isoLocus φ V hV)

/-- A morphism of sheaves of modules is an isomorphism over an open subset `U` if and only if its
restriction to `U` is an isomorphism. -/
theorem isIsoOn_iff_isIso_restrictFunctor :
    IsIsoOn φ U ↔ IsIso ((restrictFunctor U.ι).map φ) := by
  constructor
  · refine fun h ↦ Hom.isIso_iff_isIso_app.mpr fun V ↦ ?_
    exact (ConcreteCategory.isIso_iff_bijective _).mpr (h (U.ι ''ᵁ V) (U.ι_image_le V))
  · intro h V hV
    have h1 := (ConcreteCategory.isIso_iff_bijective _).mp
      (Hom.isIso_iff_isIso_app.mp h (U.ι ⁻¹ᵁ V))
    have h2 : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right]
      exact hV
    have h3 : Function.Bijective (φ.app (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))) := h1
    rwa [h2] at h3

/-- A morphism of sheaves of modules is an isomorphism over an open subset `U` if and only if its
pullback along the inclusion of `U` is an isomorphism. -/
theorem isIsoOn_iff_isIso_pullback : IsIsoOn φ U ↔ IsIso ((pullback U.ι).map φ) :=
  isIsoOn_iff_isIso_restrictFunctor.trans
    (NatIso.isIso_map_iff (restrictFunctorIsoPullback U.ι) φ)

/-- If a morphism of sheaves of modules is an isomorphism over `U`, then its pullback along a
morphism of schemes with image in `U` is an isomorphism. -/
theorem IsIsoOn.isIso_pullback (h : IsIsoOn φ U) (f : Y ⟶ X) (hf : ∀ y, f y ∈ U) :
    IsIso ((pullback f).map φ) := by
  obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ U, g ≫ U.ι = f :=
    ⟨IsOpenImmersion.lift U.ι f (by rintro _ ⟨y, rfl⟩; simpa using hf y),
      IsOpenImmersion.lift_fac _ _ _⟩
  have := isIsoOn_iff_isIso_pullback.mp h
  refine (NatIso.isIso_map_iff (pullbackComp g U.ι) φ).mp ?_
  exact inferInstanceAs (IsIso ((pullback g).map ((pullback U.ι).map φ)))

/-- If a morphism of sheaves of modules is an isomorphism over `U`, then its pullback along `f` is
an isomorphism over the inverse image of `U`. -/
theorem IsIsoOn.pullback (h : IsIsoOn φ U) (f : Y ⟶ X) :
    IsIsoOn ((Scheme.Modules.pullback f).map φ) (f ⁻¹ᵁ U) := by
  rw [isIsoOn_iff_isIso_pullback]
  refine (NatIso.isIso_map_iff (pullbackComp (f ⁻¹ᵁ U).ι f) φ).mpr ?_
  exact h.isIso_pullback _ fun y ↦ y.2

section Tensor

open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts (tensorMap)
open MathlibExt.AlgebraicGeometry.ModuleTensorPullbackSections (nativePullbackTensor)
open MathlibExt.AlgebraicGeometry.NativeTensorComparisons (tensorIso)

/-- If a morphism of sheaves of modules is an isomorphism over `U`, then so is its tensor product
with a sheaf of modules. -/
theorem IsIsoOn.tensorMap {X : Scheme.{0}} {M N : X.Modules} {φ : M ⟶ N} {U : X.Opens}
    (h : IsIsoOn φ U) (K : X.Modules) : IsIsoOn (tensorMap φ (𝟙 K)) U := by
  rw [isIsoOn_iff_isIso_pullback] at h ⊢
  let D := nativePullbackTensor U.ι
  have h1 := D.naturality φ (𝟙 K)
  have h2 : (Scheme.Modules.pullback U.ι).map
      (MathlibExt.AlgebraicGeometry.LineBundleTaskContracts.tensorMap φ (𝟙 K)) =
      (D.comparison M K).hom ≫ (tensorIso (asIso ((Scheme.Modules.pullback U.ι).map φ))
        (asIso ((Scheme.Modules.pullback U.ι).map (𝟙 K)))).hom ≫ (D.comparison N K).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact h1
  rw [h2]
  infer_instance

end Tensor

section Section

/-- The sheaf of modules `𝒪_X` of a nonempty scheme is not zero. -/
theorem not_isZero_structureModule (X : Scheme.{u}) [Nonempty X] :
    ¬ IsZero (structureModule X) := by
  intro h
  have h1 : (𝟙 (structureModule X)) = 0 := h.eq_of_src _ _
  have h2 : (1 : Γ(X, ⊤)) = 0 := congr($(congrArg (fun φ ↦ Hom.app φ ⊤) h1) (1 : Γ(X, ⊤)))
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  exact one_ne_zero h2

/-- The pullback of the structure sheaf to a nonempty scheme is not zero. -/
theorem not_isZero_pullback_structureModule [Nonempty Y] (f : Y ⟶ X) :
    ¬ IsZero ((Scheme.Modules.pullback f).obj (structureModule X)) := by
  have : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  exact fun h ↦ not_isZero_structureModule Y
    (h.of_iso (asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).symm)

/-- The unit section of the structure sheaf, as a section of the sheaf of modules `𝒪_X`. -/
private noncomputable def oneSection (V : X.Opens) : Γ(structureModule X, V) := (1 : Γ(X, V))

private theorem isZero_of_isIso_of_eq_zero (φ : M ⟶ N) (h : IsIso φ) (h0 : φ = 0) : IsZero M := by
  refine (IsZero.iff_id_eq_zero _).mpr ((IsIso.hom_inv_id φ).symm.trans ?_)
  exact (congrArg (· ≫ inv φ) h0).trans zero_comp

variable {L : X.Modules}

private theorem app_eq_smul (s : structureModule X ⟶ L) (V : X.Opens)
    (c : Γ(structureModule X, V)) : s.app V c = (show Γ(X, V) from c) • s.app V (oneSection V) := by
  refine Eq.trans ?_ (Hom.app_smul s (show Γ(X, V) from c) (oneSection V))
  exact congrArg (s.app V) (mul_one (show Γ(X, V) from c)).symm

private theorem app_one_restr (s : structureModule X ⟶ L) {V W : X.Opens} (h : V ≤ W) :
    L.restr h (s.app W (oneSection W)) = s.app V (oneSection V) := by
  rw [← app_restr]
  exact congrArg (s.app V) (map_one (X.presheaf.map (homOfLE h).op).hom)

/-- A morphism from the structure sheaf that vanishes on the global section `1` is zero. -/
private theorem eq_zero_of_app_one (s : structureModule X ⟶ L) (h : s.app ⊤ (oneSection ⊤) = 0) :
    s = 0 := by
  refine hom_ext _ _ fun V ↦ ?_
  ext c
  have h1 : s.app V c = 0 := by
    rw [app_eq_smul, ← app_one_restr s le_top, h, map_zero, smul_zero]
  exact h1

/-- A section of an invertible sheaf is an isomorphism where its coordinate in a local frame is
invertible. -/
private theorem isIsoOn_basicOpen {U : X.Opens} {e₀ : Γ(L, U)} (he₀ : IsFrameOn e₀ U)
    (s : structureModule X ⟶ L) (t : Γ(X, U)) (ht : t • e₀ = s.app U (oneSection U)) :
    IsIsoOn s (X.basicOpen t) := by
  intro V hV
  have hVU : V ≤ U := hV.trans (X.basicOpen_le t)
  let t' : Γ(X, V) := X.presheaf.map (homOfLE hVU).op t
  have ht' : IsUnit t' := by
    have h1 := (RingedSpace.isUnit_res_basicOpen X.toRingedSpace t).map
      (X.presheaf.map (homOfLE hV).op).hom
    have h2 : t' = X.presheaf.map (homOfLE hV).op
        (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) :=
      congr($(X.presheaf.map_comp (homOfLE (X.basicOpen_le t)).op (homOfLE hV).op) t)
    rw [h2]
    exact h1
  have h1 : ∀ c, s.app V c = ((show Γ(X, V) from c) * t') • L.restr hVU e₀ := fun c ↦ by
    rw [app_eq_smul, ← app_one_restr s hVU, ← ht, restr_smul, mul_smul]
  have h2 : ⇑(s.app V) = (fun g : Γ(X, V) ↦ g • L.restr hVU e₀) ∘ fun c : Γ(X, V) ↦ c * t' :=
    funext h1
  rw [h2]
  exact (he₀ hVU hVU).comp (Units.mulRight_bijective ht'.unit)

/-- Let `s` be a global section of an invertible sheaf `L` on `X` and `a` a point of `X` with values
in a field `K`. If the image of `a` is not in the locus where `s : 𝒪_X ⟶ L` is an isomorphism, then
the pullback of `s` along `a` is zero. -/
theorem pullback_map_eq_zero_of_notMem_isoLocus {K : Type u} [Field K] (a : Spec (.of K) ⟶ X)
    (hL : IsLineBundle L) (s : structureModule X ⟶ L) (z : Spec (.of K))
    (h : a z ∉ isoLocus s) : (Scheme.Modules.pullback a).map s = 0 := by
  obtain ⟨U, hU, ⟨e⟩⟩ := hL (a z)
  obtain ⟨e₀, he₀⟩ := exists_isFrameOn_of_pullback_iso_unit U e
  obtain ⟨t, ht⟩ := (he₀ le_rfl le_rfl).2 (s.app U (oneSection U))
  replace ht : t • e₀ = s.app U (oneSection U) := by
    rw [← ht]
    exact congrArg (t • ·) (L.restr_self le_rfl e₀).symm
  have hz : a z ∉ X.basicOpen t := fun hz ↦
    h (le_isoLocus_iff.mpr (isIsoOn_basicOpen he₀ s t ht) hz)
  have hsub : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  -- the coordinate of `s` vanishes at the image of `a`
  have ht0 : a.app U t = 0 := by
    rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen]
    refine bot_unique fun y hy ↦ hz ?_
    rwa [Subsingleton.elim z y]
  let η := (pullbackPushforwardAdjunction a).unit.app L
  have h0 : η.app U (s.app U (oneSection U)) = 0 := by
    rw [← ht, Hom.app_smul]
    refine (congrArg (fun r : Γ(Spec (.of K), a ⁻¹ᵁ U) ↦
      r • (show Γ((Scheme.Modules.pullback a).obj L, a ⁻¹ᵁ U) from η.app U e₀)) ht0).trans ?_
    exact zero_smul _ _
  apply ((pullbackPushforwardAdjunction a).homEquiv _ _).injective
  have h1 : (pullbackPushforwardAdjunction a).homEquiv _ _ ((Scheme.Modules.pullback a).map s) =
      s ≫ η := by
    rw [Adjunction.homEquiv_unit]
    exact ((pullbackPushforwardAdjunction a).unit.naturality s).symm
  have h2 : (pullbackPushforwardAdjunction a).homEquiv (structureModule X) _
      (0 : _ ⟶ (Scheme.Modules.pullback a).obj L) = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [h1, h2]
  refine eq_zero_of_app_one _ ?_
  let G := (Scheme.Modules.pullback a).obj L
  refine G.eq_of_restr_eq (W := a ⁻¹ᵁ ⊤) (fun _ : PUnit.{u + 1} ↦ a ⁻¹ᵁ U) (fun y _ ↦ ?_)
    (fun _ ↦ a.preimage_mono le_top) fun _ ↦ ?_
  · refine Opens.mem_iSup.mpr ⟨PUnit.unit, ?_⟩
    change a y ∈ U
    rwa [Subsingleton.elim y z]
  · refine Eq.trans ?_ (map_zero (G.restr (a.preimage_mono le_top))).symm
    refine Eq.trans ?_ h0
    refine (app_restr η (le_top : U ≤ ⊤) (s.app ⊤ (oneSection ⊤))).symm.trans ?_
    rw [app_one_restr]

/-- Let `s` be a global section of an invertible sheaf `L` on `X` and `f : Y ⟶ X` a morphism of
schemes. The locus where the pullback of `s : 𝒪_X ⟶ L` is an isomorphism lies over the locus where
`s` is an isomorphism. -/
theorem isoLocus_pullback_map_le (f : Y ⟶ X) (hL : IsLineBundle L) (s : structureModule X ⟶ L) :
    isoLocus ((Scheme.Modules.pullback f).map s) ≤ f ⁻¹ᵁ isoLocus s := by
  intro y hy
  let K := Y.residueField y
  let a : Spec (.of K) ⟶ Y := Y.fromSpecResidueField y
  by_contra h
  obtain ⟨z⟩ : Nonempty (Spec (.of K)) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  have ha : ∀ z, a z = y := Y.fromSpecResidueField_apply y
  have h1 : (Scheme.Modules.pullback (a ≫ f)).map s = 0 :=
    pullback_map_eq_zero_of_notMem_isoLocus (a ≫ f) hL s z (by
      rw [Scheme.Hom.comp_apply, ha]
      exact h)
  have h2 : IsIso ((Scheme.Modules.pullback a).map ((Scheme.Modules.pullback f).map s)) :=
    (isIsoOn_isoLocus _).isIso_pullback a fun z ↦ (ha z).symm ▸ hy
  have h3 : IsIso ((Scheme.Modules.pullback (a ≫ f)).map s) :=
    (NatIso.isIso_map_iff (pullbackComp a f) s).mp h2
  have : Nonempty (Spec (.of K)) := ⟨z⟩
  exact not_isZero_pullback_structureModule (a ≫ f) (isZero_of_isIso_of_eq_zero _ h3 h1)

end Section

end AlgebraicGeometry.Scheme.Modules
