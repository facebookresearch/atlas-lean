/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Coherent
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Localization.Free
public import MathlibExt.AlgebraicGeometry.AffineCoefficientModules
public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.VectorBundlePullback

@[expose] public noncomputable section

/-!
# Vector bundles from free modules of sections

A quasi-coherent module whose sections over an affine open set are free on a finite basis is
trivial over that open set.
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.AffineVanishing
open MathlibExt.AlgebraicGeometry.CoherentClosure

universe u

-- The sheaf associated to a free module with a basis of `n` elements is the trivial bundle.
private theorem nonempty_tilde_iso_trivialBundle {R : CommRingCat.{u}} (M : ModuleCat.{u} R) {n : ℕ}
    (b : Module.Basis (Fin n) R M) :
    Nonempty ((tilde.functor R).obj M ≅ trivialBundle (Spec R) n) :=
  let e : M ≅ ModuleCat.of R (ULift.{u} (Fin n) →₀ R) :=
    ((b.reindex Equiv.ulift.symm).repr).toModuleIso
  ⟨(tilde.functor R).mapIso e ≪≫ tildeFinsupp (ULift.{u} (Fin n)) ≪≫
    Scheme.Modules.freeIsoTrivialBundle.{u} (X := Spec R) n⟩

-- Restricting along an equality of open sets and back is the identity.
theorem map_map_of_eq {X : Scheme.{u}} (F : X.Modules) {V W : X.Opens} (h : V = W) (m : Γ(F, V)) :
    F.presheaf.map (homOfLE h.le).op (F.presheaf.map (homOfLE h.ge).op m) = m := by
  exact (ModulesCohomology.rs_rs F h.ge h.le m).trans (ModulesCohomology.rs_self F _ m)

-- The comparison of the functions on `U` with those on the image of `Spec Γ(X, U)`.
private theorem appIso_inv_ΓSpecIso_inv {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (h : hU.fromSpec ''ᵁ ⊤ = U) (r : Γ(X, U)) :
    (hU.fromSpec.appIso ⊤).inv ((Scheme.ΓSpecIso Γ(X, U)).inv r) =
      X.presheaf.map (homOfLE h.le).op r := by
  have key : X.presheaf.map (homOfLE h.le).op ≫ (hU.fromSpec.appIso ⊤).hom =
      (Scheme.ΓSpecIso Γ(X, U)).inv := by
    rw [Scheme.Hom.appIso_hom, hU.fromSpec.naturality_assoc, hU.fromSpec_app_self]
    simp only [Category.assoc, ← Functor.map_comp]
    refine Eq.trans ?_ (Category.comp_id _)
    congr 1
  rw [← key]
  simp

-- The scalars of `Γ(X, U)` act on the sections of the restriction of a module to `Spec Γ(X, U)`
-- as they act on its sections over `U`.
private theorem smul_restrict_fromSpec {X : Scheme.{u}} (F : X.Modules) {U : X.Opens}
    (hU : IsAffineOpen U) (h : hU.fromSpec ''ᵁ ⊤ = U) (r : Γ(X, U)) (m : Γ(F, U)) :
    let N := moduleSpecΓFunctor.obj ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F)
    let m' : N := F.presheaf.map (homOfLE h.le).op m
    F.presheaf.map (homOfLE h.le).op (r • m) = r • m' := by
  intro N m'
  refine (Scheme.Modules.map_smul F (homOfLE h.le) r m).trans ?_
  rw [← appIso_inv_ΓSpecIso_inv hU h r]
  rfl

-- A quasi-coherent module with a basis of `n` sections over an affine open set is trivial of
-- rank `n` over that open set.
theorem nonempty_iso_trivialBundle_of_basis {X : Scheme.{u}} (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (b : Module.Basis (Fin n) Γ(X, U) Γ(F, U)) :
    Nonempty ((Scheme.Modules.pullback U.ι).obj F ≅ trivialBundle U n) := by
  let G := (Scheme.Modules.restrictFunctor hU.fromSpec).obj F
  have h : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  let ρ : Γ(F, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj G :=
    { toFun := fun m ↦ F.presheaf.map (homOfLE h.le).op m
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r m ↦ smul_restrict_fromSpec F hU h r m
      invFun := fun m ↦ F.presheaf.map (homOfLE h.ge).op m
      left_inv := fun m ↦ map_map_of_eq F h.symm m
      right_inv := fun m ↦ map_map_of_eq F h m }
  obtain ⟨e⟩ := nonempty_tilde_iso_trivialBundle _ (b.map ρ)
  have hG : IsIso (Scheme.Modules.fromTildeΓ G) :=
    isIso_fromTildeΓ_iff.2 ((isQuasicoherent_iff F).1 hF U hU)
  let i : (Scheme.Modules.pullback hU.fromSpec).obj F ≅ trivialBundle _ n :=
    (Scheme.Modules.restrictFunctorIsoPullback _).symm.app F ≪≫
      (asIso (Scheme.Modules.fromTildeΓ G)).symm ≪≫ e
  have hι : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
    rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
  exact ⟨(Scheme.Modules.pullbackCongr hι.symm).app F ≪≫
    ((Scheme.Modules.pullbackComp hU.isoSpec.hom hU.fromSpec).app F).symm ≪≫
    (Scheme.Modules.pullback hU.isoSpec.hom).mapIso i ≪≫ pullbackTrivialBundleIso _ n⟩

-- The rank of a vector bundle on a nonempty scheme is unique.
theorem vb_rank_unique {X : Scheme.{u}} [Nonempty X] {E : X.Modules} {m n : ℕ}
    (hm : IsVectorBundle E m) (hn : IsVectorBundle E n) : m = n := by
  let x : X := Classical.arbitrary X
  obtain ⟨V, hxV, _, hV⟩ := hm.exists_basis x
  obtain ⟨W, hxW, _, hW⟩ := hn.exists_basis x
  obtain ⟨b, -⟩ := hV (V ⊓ W) inf_le_left
  obtain ⟨c, -⟩ := hW (V ⊓ W) inf_le_right
  have : Nonempty ((V ⊓ W : X.Opens) : Scheme.{u}) := ⟨⟨x, hxV, hxW⟩⟩
  have : Nontrivial Γ(X, V ⊓ W) := by
    have := X.presheaf.germ (V ⊓ W) x ⟨hxV, hxW⟩
    exact this.hom.domain_nontrivial
  simpa using b.indexEquiv c |> Fintype.card_congr

-- On an integral scheme, a module that is trivial of some finite rank near every point is a
-- vector bundle.
theorem exists_isVectorBundle_of_locally {X : Scheme.{u}} [IsIntegral X] (F : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ,
      Nonempty ((Scheme.Modules.pullback U.ι).obj F ≅ trivialBundle U n)) :
    ∃ r, IsVectorBundle F r := by
  obtain ⟨U₀, h₀, r, ⟨i₀⟩⟩ := h (genericPoint X)
  refine ⟨r, fun x ↦ ?_⟩
  obtain ⟨U, hx, n, ⟨i⟩⟩ := h x
  suffices hn : n = r by
    subst hn
    exact ⟨U, hx, ⟨i⟩⟩
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.2).mpr (by simpa using ⟨x, hx⟩)
  let W : X.Opens := U ⊓ U₀
  have : Nonempty (W : Scheme.{u}) := ⟨⟨genericPoint X, hη, h₀⟩⟩
  have restr {V : X.Opens} (hV : W ≤ V) {m : ℕ}
      (j : (Scheme.Modules.pullback V.ι).obj F ≅ trivialBundle V m) :
      IsVectorBundle ((Scheme.Modules.pullback W.ι).obj F) m :=
    vb_of_iso (isVectorBundle_trivialBundle _ m)
      ((pullbackTrivialBundleIso (X.homOfLE hV) m).symm ≪≫
        (Scheme.Modules.pullback (X.homOfLE hV)).mapIso j.symm ≪≫
        (Scheme.Modules.pullbackComp _ _).app F ≪≫
        (Scheme.Modules.pullbackCongr (X.homOfLE_ι hV)).app F)
  exact vb_rank_unique (restr inf_le_left i) (restr inf_le_right i₀)

-- A module that becomes trivial after pullback along an open immersion is trivial on its
-- range.
private theorem nonempty_iso_trivialBundle_opensRange {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j]
    {F : X.Modules} {n : ℕ} (i : (Scheme.Modules.pullback j).obj F ≅ trivialBundle Y n) :
    Nonempty ((Scheme.Modules.pullback j.opensRange.ι).obj F ≅ trivialBundle j.opensRange n) := by
  have h : j.isoOpensRange.inv ≫ j = j.opensRange.ι := by simp
  exact ⟨(Scheme.Modules.pullbackCongr h.symm).app F ≪≫
    ((Scheme.Modules.pullbackComp _ j).app F).symm ≪≫
    (Scheme.Modules.pullback _).mapIso i ≪≫ pullbackTrivialBundleIso _ n⟩

-- Extension of scalars of a module along an algebra map is the tensor product.
private theorem nonempty_extendScalars_equiv {R : CommRingCat.{u}}
    (S : Type u) [CommRing S] [Algebra R S]
    (M : ModuleCat.{u} R) :
    Nonempty (TensorProduct R S M ≃ₗ[S] (ModuleCat.extendScalars (algebraMap R S)).obj M) := by
  let S₀ := (ModuleCat.restrictScalars (algebraMap R S)).obj (ModuleCat.of S S)
  let e₀ : S ≃ₗ[R] S₀ :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ Algebra.smul_def r x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let c : TensorProduct R S M ≃ₗ[R] TensorProduct R S₀ M :=
    TensorProduct.congr e₀ (LinearEquiv.refl R M)
  let N := (ModuleCat.extendScalars (algebraMap R S)).obj M
  let c' : TensorProduct R S M ≃ N := c.toEquiv
  have hadd : ∀ x y, c' (x + y) = c' x + c' y := fun x y ↦ map_add c x y
  have hsmul : ∀ (a : S) x, c' (a • x) = a • c' x := by
    intro a x
    induction x with
    | tmul b m => rfl
    | add x y hx hy => rw [smul_add, hadd, hadd, hx, hy, smul_add]
  exact ⟨{ c' with map_add' := hadd, map_smul' := hsmul }⟩

-- A quasi-coherent module is trivial near a point of an affine open set over which its sections
-- form a finitely presented module that is free after localization at the prime ideal of the
-- point.
private theorem exists_trivial_of_free_localizedModule {X : Scheme.{u}} (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) {U : X.Opens}
    (hU : IsAffineOpen U) [Module.FinitePresentation Γ(X, U) Γ(F, U)] {x : X} (hx : x ∈ U)
    (hfree : ∀ p : PrimeSpectrum Γ(X, U), hU.fromSpec p = x →
      Module.Free (Localization.AtPrime p.asIdeal)
        (LocalizedModule p.asIdeal.primeCompl Γ(F, U))) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ n : ℕ,
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ trivialBundle V n) := by
  let R : CommRingCat.{u} := Γ(X, U)
  let G := (Scheme.Modules.restrictFunctor hU.fromSpec).obj F
  let M : ModuleCat.{u} R := moduleSpecΓFunctor.obj G
  have h : hU.fromSpec ''ᵁ ⊤ = U := by
    rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  let ρ : Γ(F, U) ≃ₗ[Γ(X, U)] M :=
    { toFun := fun m ↦ F.presheaf.map (homOfLE h.le).op m
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun r m ↦ smul_restrict_fromSpec F hU h r m
      invFun := fun m ↦ F.presheaf.map (homOfLE h.ge).op m
      left_inv := fun m ↦ map_map_of_eq F h.symm m
      right_inv := fun m ↦ map_map_of_eq F h m }
  have : Module.FinitePresentation R M := Module.FinitePresentation.of_equiv ρ
  have hG : IsIso (Scheme.Modules.fromTildeΓ G) :=
    isIso_fromTildeΓ_iff.2 ((isQuasicoherent_iff F).1 hF U hU)
  let i : (Scheme.Modules.pullback hU.fromSpec).obj F ≅ (tilde.functor R).obj M :=
    (Scheme.Modules.restrictFunctorIsoPullback _).symm.app F ≪≫
      (asIso (Scheme.Modules.fromTildeΓ G)).symm
  obtain ⟨p, rfl⟩ : ∃ p, hU.fromSpec p = x := by
    have : x ∈ hU.fromSpec.opensRange := by rwa [hU.opensRange_fromSpec]
    exact this
  let P : Ideal R := p.asIdeal
  have : P.IsPrime := p.isPrime
  have hPfree : Module.Free (Localization.AtPrime P) (LocalizedModule P.primeCompl M) := by
    have := hfree p rfl
    exact Module.Free.of_equiv (IsLocalizedModule.mapEquiv P.primeCompl
      (LocalizedModule.mkLinearMap P.primeCompl Γ(F, U))
      (LocalizedModule.mkLinearMap P.primeCompl M) (Localization.AtPrime P) ρ)
  obtain ⟨r, hr, hfree', -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl M) (Localization.AtPrime P)
  let S : CommRingCat.{u} := .of (Localization.Away r)
  let g : R ⟶ S := CommRingCat.ofHom (algebraMap R (Localization.Away r))
  let N : ModuleCat.{u} S := (ModuleCat.extendScalars g.hom).obj M
  have hrange : p ∈ Set.range (Spec.map g) := by
    have := PrimeSpectrum.localization_away_comap_range (Localization.Away r) r
    exact this.ge hr
  obtain ⟨q, hq⟩ := hrange
  have : Nontrivial (Localization.Away r) := PrimeSpectrum.nontrivial q
  have hN : Nonempty (Module.Basis (Fin (Module.finrank (Localization.Away r)
      (LocalizedModule.Away r M))) S N) := by
    let f := LocalizedModule.mkLinearMap (.powers r) M
    have : Module.Finite (Localization.Away r) (LocalizedModule.Away r M) :=
      Module.Finite.of_isLocalizedModule (.powers r) (Rₚ := Localization.Away r) f
    let e : TensorProduct R (Localization.Away r) M ≃ₗ[Localization.Away r]
        LocalizedModule.Away r M :=
      ((isLocalizedModule_iff_isBaseChange (.powers r) (Localization.Away r) f).1
        inferInstance).equiv
    obtain ⟨c⟩ := nonempty_extendScalars_equiv (Localization.Away r) M
    exact ⟨(Module.finBasis (Localization.Away r) (LocalizedModule.Away r M)).map
      (e.symm.trans c)⟩
  obtain ⟨b⟩ := hN
  obtain ⟨e⟩ := nonempty_tilde_iso_trivialBundle N b
  have : IsOpenImmersion (Spec.map g) :=
    IsOpenImmersion.of_isLocalization r
  let j := Spec.map g ≫ hU.fromSpec
  refine ⟨j.opensRange, ?_, _, nonempty_iso_trivialBundle_opensRange j
    (((Scheme.Modules.pullbackComp (Spec.map g) hU.fromSpec).app F).symm ≪≫
      (Scheme.Modules.pullback (Spec.map g)).mapIso i ≪≫
      (AffineCoefficientModules.pullbackTildeIso g).app M ≪≫ e)⟩
  exact ⟨q, by rw [Scheme.Hom.comp_apply, hq]⟩

-- Near every point of an affine open set over which its sections form a finite projective module,
-- a quasi-coherent module is trivial.
theorem exists_trivial_of_projective {X : Scheme.{u}} (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F) {U : X.Opens}
    (hU : IsAffineOpen U) [Module.Finite Γ(X, U) Γ(F, U)] [Module.Projective Γ(X, U) Γ(F, U)]
    {x : X} (hx : x ∈ U) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ n : ℕ,
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ trivialBundle V n) := by
  have : Module.FinitePresentation Γ(X, U) Γ(F, U) :=
    Module.finitePresentation_of_projective Γ(X, U) Γ(F, U)
  refine exists_trivial_of_free_localizedModule F hF hU hx fun p _ ↦ ?_
  let f := LocalizedModule.mkLinearMap p.asIdeal.primeCompl Γ(F, U)
  have : Module.Finite (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl Γ(F, U)) :=
    Module.Finite.of_isLocalizedModule p.asIdeal.primeCompl
      (Rₚ := Localization.AtPrime p.asIdeal) f
  have : Module.Projective (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl Γ(F, U)) :=
    Module.projective_of_isLocalizedModule p.asIdeal.primeCompl f
  exact Module.free_of_flat_of_isLocalRing

-- On an integral locally noetherian scheme, a coherent module is trivial near the generic
-- point.
theorem exists_trivial_genericPoint {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (F : X.Modules) (hF : Coh F) :
    ∃ V : X.Opens, genericPoint X ∈ V ∧ ∃ n : ℕ,
      Nonempty ((Scheme.Modules.pullback V.ι).obj F ≅ trivialBundle V n) := by
  obtain ⟨U, hU, hx, -⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
    (show genericPoint X ∈ (⊤ : X.Opens) from trivial)
  have hU : IsAffineOpen U := hU
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := hF.2 U hU
  have : Module.FinitePresentation Γ(X, U) Γ(F, U) := Module.finitePresentation_of_finite _ _
  refine exists_trivial_of_free_localizedModule F hF.1.isQuasicoherent hU hx fun p hp ↦ ?_
  have : Nonempty (Spec Γ(X, U)) := ⟨p⟩
  have hbot : p.asIdeal = ⊥ := by
    have h1 : hU.fromSpec (genericPoint (Spec Γ(X, U))) = genericPoint X :=
      genericPoint_eq_of_isOpenImmersion hU.fromSpec
    have h2 : p = genericPoint (Spec Γ(X, U)) :=
      hU.fromSpec.isOpenEmbedding.injective (hp.trans h1.symm)
    rw [h2, genericPoint_eq_bot_of_affine]
    rfl
  have hM : p.asIdeal.primeCompl = nonZeroDivisors Γ(X, U) := by
    ext a
    rw [mem_nonZeroDivisors_iff_ne_zero]
    change a ∉ p.asIdeal ↔ a ≠ 0
    rw [hbot, Ideal.mem_bot]
  have hl (S : Submonoid Γ(X, U)) (hS : p.asIdeal.primeCompl = S) :
      IsLocalization S (Localization.AtPrime p.asIdeal) := by
    subst hS
    infer_instance
  have : IsFractionRing Γ(X, U) (Localization.AtPrime p.asIdeal) := hl _ hM
  have hfield : IsField (Localization.AtPrime p.asIdeal) :=
    (IsFractionRing.toField Γ(X, U) (K := Localization.AtPrime p.asIdeal)).toIsField
  let := hfield.toField
  exact Module.Free.of_divisionRing (Localization.AtPrime p.asIdeal) _

-- On an integral scheme, a quasi-coherent module whose sections over every affine open set form a
-- finite projective module is a vector bundle.
theorem exists_isVectorBundle_of_projective {X : Scheme.{u}} [IsIntegral X] (F : X.Modules)
    (hF : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F)
    (hf : ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U))
    (hp : ∀ U : X.Opens, IsAffineOpen U → Module.Projective Γ(X, U) Γ(F, U)) :
    ∃ r, IsVectorBundle F r :=
  exists_isVectorBundle_of_locally F fun x ↦ by
    obtain ⟨U, hU, hx, -⟩ := (Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens)
      (show x ∈ (⊤ : X.Opens) from trivial)
    have := hf U hU
    have := hp U hU
    exact exists_trivial_of_projective F hF hU hx

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
