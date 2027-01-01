/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.FormalOmega.InvertibleModule
public import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
public import MathlibExt.AlgebraicGeometry.Modules.LocallyFreeOfRank
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundleOfSections
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundlePullback
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree

@[expose] public section

/-!
# Line bundles on affine schemes

The sections of a line bundle over an affine open set form an invertible module. On an affine
scheme whose ring of functions is a domain with greatest common divisors, every line bundle is
trivial.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

variable {X : Scheme.{u}}

-- The restriction of the sections of a vector bundle from an affine open set to a basic open
-- subset is a localization.
private theorem vb_isLocalizedModule_basicOpen {E : X.Modules} {r : ℕ}
    (hE : IsVectorBundle E r) {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    IsLocalizedModule.Away f (E.val.map (homOfLE (X.basicOpen_le f)).op).hom := by
  apply Scheme.Modules.isLocalizedModule_basicOpen_of_locally E U f _ hU
  intro x
  obtain ⟨V, hxV, e, he⟩ := hE.exists_basis x
  refine ⟨V, hxV, fun W hW hWV g ↦ ?_⟩
  have hDW := X.basicOpen_le g
  obtain ⟨b, hb⟩ := he W hWV
  obtain ⟨c, hc⟩ := he (X.basicOpen g) (hDW.trans hWV)
  let : Module Γ(X, W) Γ(E, X.basicOpen g) :=
    Module.compHom _ (algebraMap Γ(X, W) Γ(X, X.basicOpen g))
  have : IsScalarTower Γ(X, W) Γ(X, X.basicOpen g) Γ(E, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsLocalization.Away g Γ(X, X.basicOpen g) := hW.isLocalization_basicOpen g
  let ρ : Γ(E, W) →ₗ[Γ(X, W)] Γ(E, X.basicOpen g) := (E.val.map (homOfLE hDW).op).hom
  let l := Finsupp.linearCombination Γ(X, W) (c : Fin r → Γ(E, X.basicOpen g))
  have : IsLocalizedModule.Away g l :=
    (isLocalizedModule_iff_isBaseChange (.powers g) Γ(X, X.basicOpen g) l).mpr
      (IsBaseChange.of_basis Γ(X, W) c)
  have eq : ρ = l ∘ₗ b.repr.toLinearMap := b.ext fun i ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, l,
      Finsupp.linearCombination_single, one_smul]
    change E.presheaf.map (homOfLE hDW).op (b i) = c i
    rw [hb, hc, ← CategoryTheory.comp_apply, ← Functor.map_comp]
    rfl
  change IsLocalizedModule.Away g ρ
  rw [eq]
  exact IsLocalizedModule.of_linearEquiv_right _ l b.repr

-- The sections of a vector bundle of rank one over an affine open set form an invertible
-- module.
private theorem vb_invertible_sections {L : X.Modules} (hL : IsVectorBundle L 1)
    {U : X.Opens} (hU : IsAffineOpen U) : Module.Invertible Γ(X, U) Γ(L, U) := by
  let t : Set Γ(X, U) := {f | Module.Invertible Γ(X, X.basicOpen f) Γ(L, X.basicOpen f)}
  have ht : Ideal.span t = ⊤ := by
    rw [← hU.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨V, hxV, e, he⟩ := hL.exists_basis x
    obtain ⟨f, hfV, hxf⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
    obtain ⟨b, -⟩ := he (X.basicOpen f) hfV
    let i : Γ(L, X.basicOpen f) ≃ₗ[Γ(X, X.basicOpen f)] Γ(X, X.basicOpen f) :=
      b.repr.trans (Finsupp.uniqueLinearEquiv _ _ 0)
    exact Opens.mem_iSup.mpr ⟨⟨f, Module.Invertible.congr i.symm⟩, hxf⟩
  let (f : t) : Module Γ(X, U) Γ(L, X.basicOpen f.1) :=
    Module.compHom _ (algebraMap Γ(X, U) Γ(X, X.basicOpen f.1))
  have (f : t) : IsScalarTower Γ(X, U) Γ(X, X.basicOpen f.1) Γ(L, X.basicOpen f.1) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have (f : t) : IsLocalization.Away f.1 Γ(X, X.basicOpen f.1) := hU.isLocalization_basicOpen f.1
  let ρ (f : t) : Γ(L, U) →ₗ[Γ(X, U)] Γ(L, X.basicOpen f.1) :=
    (L.val.map (homOfLE (X.basicOpen_le f.1)).op).hom
  have (f : t) : IsLocalizedModule (Submonoid.powers f.1) (ρ f) :=
    vb_isLocalizedModule_basicOpen hL hU f.1
  exact Module.Invertible.of_isLocalizedModule_of_span_eq_top t ht ρ fun f ↦ f.2

-- A sheaf of modules whose restriction to the whole space is trivial of rank `r` is trivial of
-- rank `r`.
private theorem nonempty_iso_trivialBundle_of_top {F : X.Modules} {r : ℕ}
    (h : Nonempty ((Scheme.Modules.pullback (⊤ : X.Opens).ι).obj F ≅
      trivialBundle (⊤ : X.Opens) r)) : Nonempty (F ≅ trivialBundle X r) := by
  obtain ⟨i⟩ := h
  have : IsIso (⊤ : X.Opens).ι := by rw [← Scheme.topIso_hom]; infer_instance
  let j : X ⟶ (⊤ : X.Opens) := inv (⊤ : X.Opens).ι
  exact ⟨(Scheme.Modules.pullbackId X).symm.app F ≪≫
    (Scheme.Modules.pullbackCongr (IsIso.inv_hom_id (⊤ : X.Opens).ι).symm).app F ≪≫
    (Scheme.Modules.pullbackComp j (⊤ : X.Opens).ι).symm.app F ≪≫
    (Scheme.Modules.pullback j).mapIso i ≪≫ pullbackTrivialBundleIso j r⟩

-- **Line bundles on affine schemes with GCD domains as coordinate rings are trivial.** On an affine
-- scheme whose ring of functions is a domain with greatest common divisors, every line bundle is
-- trivial.
private theorem nonempty_iso_structureModule_of_isLineBundle [IsAffine X] [IsDomain Γ(X, ⊤)]
    [IsGCDMonoid Γ(X, ⊤)] {L : X.Modules} (hL : IsLineBundle L) :
    Nonempty (L ≅ structureModule X) := by
  have hL1 := (isVectorBundle_one_iff L).mpr hL
  have := vb_invertible_sections hL1 (isAffineOpen_top X)
  have : Module.Free Γ(X, ⊤) Γ(L, ⊤) := inferInstance
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp this
  let b : Module.Basis (Fin 1) Γ(X, ⊤) Γ(L, ⊤) :=
    .ofRepr (e.trans (Finsupp.uniqueLinearEquiv _ _ 0).symm)
  obtain ⟨i⟩ := nonempty_iso_trivialBundle_of_top
    (nonempty_iso_trivialBundle_of_basis L (vb_isQuasicoherent hL1) (isAffineOpen_top X) b)
  exact ⟨i ≪≫ coproductUniqueIso _⟩

-- Every line bundle on the spectrum of a unique factorization domain is trivial.
theorem nonempty_iso_structureModule_of_isLineBundle_spec {A : Type u} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {L : (Spec (.of A)).Modules} (hL : IsLineBundle L) :
    Nonempty (L ≅ structureModule (Spec (.of A))) := by
  let e : Γ(Spec (.of A), ⊤) ≃+* A := (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have : IsDomain Γ(Spec (.of A), ⊤) := e.toMulEquiv.isDomain A
  have : UniqueFactorizationMonoid Γ(Spec (.of A), ⊤) :=
    e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsGCDMonoid Γ(Spec (.of A), ⊤) := ⟨UniqueFactorizationMonoid.toGCDMonoid _⟩
  exact nonempty_iso_structureModule_of_isLineBundle hL

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
