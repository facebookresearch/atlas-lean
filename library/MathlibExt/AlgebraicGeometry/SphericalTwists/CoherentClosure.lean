/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SphericalTwists.AffineVanishing
public import MathlibExt.AlgebraicGeometry.BoundedCoherent
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Bounded coherent objects are closed under cones

Quasi-coherence and coherence of module sheaves are tested on affine open subsets
(`isQuasicoherent_iff`, `coherentModule_iff`). On a locally noetherian scheme, the bounded coherent
objects of the derived category are closed under extensions (`boundedCoherent_ext₂`) and shifts
(`boundedCoherent_shift`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.CoherentClosure

open AffineVanishing SectionExt BoundedCoherent

noncomputable section

variable {X : Scheme.{u}}

/-- **Quasi-coherence tested on affine open subsets.** The statement that a module sheaf `F` on a
scheme `X` is, over every affine open subset `U`, isomorphic to the sheaf on `Spec Γ(X, U)`
associated to a module. -/
def QC (F : X.Modules) : Prop :=
  ∀ (U : X.Opens) (hU : IsAffineOpen U), qc _ ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F)

-- Transport of a presentation along an isomorphism.
def presOfIso {F G : X.Modules} (e : F ≅ G) (p : SheafOfModules.Presentation F) :
    SheafOfModules.Presentation G :=
  @SheafOfModules.Presentation.ofIsIso.{u, u, u} _ _ _ X.ringCatSheaf _ _ F G e.hom
    ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩ p

lemma qc_presentation {R : CommRingCat.{u}} {F : (Spec R).Modules} (h : qc R F) :
    Nonempty (SheafOfModules.Presentation F) := by
  obtain ⟨M, ⟨a⟩⟩ := h
  exact ⟨presOfIso a (presentationTilde.{u} M .univ (by simp) _ (Submodule.span_eq _))⟩

-- The structure sheaf restricted to an open, over the slice site.
def unitOver (U : X.Opens) :
    (Scheme.Modules.overEquiv U).inverse.obj (SheafOfModules.unit (U : Scheme.{u}).ringCatSheaf) ≅
      SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (Scheme.Modules.overEquiv U).inverse.mapIso
    ((Scheme.Modules.restrictUnitIso U.ι).symm ≪≫
      ((Scheme.Modules.overFunctorEquiv U).symm.app (SheafOfModules.unit X.ringCatSheaf))) ≪≫
    (Scheme.Modules.overEquiv U).unitIso.symm.app
      ((SheafOfModules.overFunctor X.ringCatSheaf U).obj (SheafOfModules.unit X.ringCatSheaf))

set_option backward.isDefEq.respectTransparency false in
lemma nonempty_presentation_over (F : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (h : qc _ ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F)) :
    Nonempty (SheafOfModules.Presentation (SheafOfModules.over F U)) := by
  obtain ⟨p⟩ := qc_presentation h
  let p₁ := Scheme.Modules.presentationRestrict hU.isoSpec.hom p
  let e₁ : (Scheme.Modules.restrictFunctor hU.isoSpec.hom).obj
      ((Scheme.Modules.restrictFunctor hU.fromSpec).obj F) ≅
      (Scheme.Modules.restrictFunctor U.ι).obj F :=
    (Scheme.Modules.restrictFunctorComp _ _).symm.app F ≪≫
      (Scheme.Modules.restrictFunctorCongr (by
        rw [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F
  let p₂ : SheafOfModules.Presentation ((Scheme.Modules.restrictFunctor U.ι).obj F) :=
    presOfIso e₁ p₁
  have h0 : PreservesColimitsOfSize.{u, u} (Scheme.Modules.overEquiv U).inverse :=
    (Scheme.Modules.overEquiv U).symm.toAdjunction.leftAdjoint_preservesColimits
  let p₃ := SheafOfModules.Presentation.map p₂ (Scheme.Modules.overEquiv U).inverse
    (unitOver U).symm
  let e₂ : (Scheme.Modules.overEquiv U).inverse.obj ((Scheme.Modules.restrictFunctor U.ι).obj F) ≅
      SheafOfModules.over F U :=
    (Scheme.Modules.overEquiv U).inverse.mapIso ((Scheme.Modules.overFunctorEquiv U).symm.app F) ≪≫
      (Scheme.Modules.overEquiv U).unitIso.symm.app _
  exact ⟨SheafOfModules.Presentation.ofIsIso e₂.hom p₃⟩

/-- **Quasi-coherence is tested on affine open subsets.** A module sheaf on a scheme `X` is
quasi-coherent if and only if, over every affine open subset `U`, it is isomorphic to the sheaf on
`Spec Γ(X, U)` associated to a module. -/
theorem isQuasicoherent_iff (F : X.Modules) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F ↔ QC F := by
  constructor
  · intro h U hU
    exact (qc_iff _).2 (Scheme.Modules.isQuasicoherent_restrictFunctor hU.fromSpec F)
  · intro h
    let D : SheafOfModules.QuasicoherentData.{u} (R := X.ringCatSheaf) F :=
      { I := X.affineOpens
        X := fun U => U.1
        coversTop := by
          rw [Opens.coversTop_iff]
          exact iSup_affineOpens_eq_top X
        presentation := fun U => (nonempty_presentation_over F U.2 (h _ U.2)).some }
    exact D.isQuasicoherent

section Tilde

variable {R : CommRingCat.{u}}

lemma tilde_map_injective {A B : ModuleCat.{u} R} (f : A ⟶ B) [Mono f] (g : R) :
    Function.Injective (((tilde.functor R).map f).app (PrimeSpectrum.basicOpen g)) := by
  let tA := (tilde.toOpen A (PrimeSpectrum.basicOpen g)).hom
  let tB := (tilde.toOpen B (PrimeSpectrum.basicOpen g)).hom
  have hA : IsLocalizedModule (Submonoid.powers g) tA := inferInstance
  have hB : IsLocalizedModule (Submonoid.powers g) tB := inferInstance
  let φ := ((modulesSpecToSheaf.map (tilde.map f)).1.app
    (op (PrimeSpectrum.basicOpen g : (Spec R).Opens))).hom
  have hf : ∀ a, φ (tA a) = tB (f a) :=
    fun a => congr($(tilde.toOpen_map_app f (PrimeSpectrum.basicOpen g)) a)
  have h0 : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, c⟩, hac⟩ := IsLocalizedModule.surj (Submonoid.powers g) tA x
    have h1 : tB (f a) = 0 := by
      rw [← hf, ← hac]
      change φ (c.1 • x) = 0
      rw [map_smul, hx, smul_zero]
    obtain ⟨m, hm⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) tB).1 h1
    have hinj : Function.Injective f := (ModuleCat.mono_iff_injective f).1 inferInstance
    have h2 : m • a = 0 := by
      apply hinj
      rw [map_zero, ← hm]
      exact f.hom.map_smul m.1 a
    have h3 : tA a = 0 := (IsLocalizedModule.eq_zero_iff (Submonoid.powers g) tA).2 ⟨m, h2⟩
    have h4 : c • x = 0 := hac.trans h3
    exact IsLocalizedModule.smul_injective tA c (h4.trans (smul_zero c).symm)
  exact h0

/-- **The associated sheaf functor is left exact.** For a commutative ring `R`, the functor that
sends an `R`-module to the associated module sheaf on `Spec R` preserves finite limits. -/
instance instPreservesFiniteLimitsTildeFunctor : PreservesFiniteLimits (tilde.functor R) := by
  have h1 : PreservesFiniteColimits (tilde.functor R) := inferInstance
  refine (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).2 fun S hS => ?_
  have := hS.mono_f
  refine ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 h1 S hS).1, ?_⟩
  refine mono_of_injective_app _ fun U => ?_
  rw [injective_iff_map_eq_zero]
  intro s hs
  let G := (tilde.functor R).obj S.X₁
  refine TopCat.Presheaf.section_ext (⟨G.presheaf, G.isSheaf⟩ : TopCat.Sheaf Ab.{u} (Spec R)) U
    _ _ ?_
  intro z hz
  obtain ⟨_, ⟨g, rfl⟩, hzg, hgU⟩ := basics_isBasis U z hz
  have h3 : G.presheaf.map (homOfLE hgU).op s = 0 := by
    apply tilde_map_injective S.f g
    rw [map_zero]
    refine (congr($(((tilde.functor R).map S.f).mapPresheaf.naturality
      (homOfLE hgU).op) s)).trans ?_
    refine (congrArg (((tilde.functor R).obj S.X₂).presheaf.map (homOfLE hgU).op) hs).trans ?_
    exact map_zero _
  have h4 := G.presheaf.germ_res_apply (homOfLE hgU) z hzg s
  refine h4.symm.trans ?_
  refine (congrArg _ h3).trans ?_
  exact (map_zero _).trans (map_zero _).symm

lemma qc_kernel {M N : (Spec R).Modules} (hM : qc R M) (hN : qc R N) (φ : M ⟶ N) :
    qc R (kernel φ) := by
  obtain ⟨A, ⟨a⟩⟩ := hM
  obtain ⟨B, ⟨b⟩⟩ := hN
  obtain ⟨f, hf⟩ := (tilde.functor R).map_surjective (a.hom ≫ φ ≫ b.inv)
  refine ⟨kernel f, ⟨PreservesKernel.iso (tilde.functor R) f ≪≫ kernel.mapIso _ _ a b ?_⟩⟩
  rw [hf]
  simp

lemma qc_ext {S : ShortComplex (Spec R).Modules} (hS : S.ShortExact) (h₁ : qc R S.X₁)
    (h₃ : qc R S.X₃) : qc R S.X₂ := by
  have := hS.mono_f
  have hv : Van 1 (⊤ : (Spec R).Opens) S.X₁ := van_top 0 R S.X₁ h₁
  have hsurj : Function.Surjective (S.g.app ⊤) := surjective_of_van hS hv
  have hadd : (moduleSpecΓFunctor (R := R)).Additive := tilde.adjunction.right_adjoint_additive
  have hΓ : (S.map (moduleSpecΓFunctor (R := R))).ShortExact := by
    have h4 : PreservesLimitsOfSize.{0, 0} (moduleSpecΓFunctor (R := R)) :=
      tilde.adjunction.rightAdjoint_preservesLimits
    have h5 : PreservesFiniteLimits (moduleSpecΓFunctor (R := R)) := inferInstance
    exact { exact := hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance
            mono_f := inferInstanceAs (Mono ((moduleSpecΓFunctor (R := R)).map S.f))
            epi_g := (ModuleCat.epi_iff_surjective _).2 hsurj }
  have hT := hΓ.map_of_exact (tilde.functor R)
  let φ : (S.map (moduleSpecΓFunctor (R := R))).map (tilde.functor R) ⟶ S :=
    { τ₁ := Scheme.Modules.fromTildeΓ S.X₁
      τ₂ := Scheme.Modules.fromTildeΓ S.X₂
      τ₃ := Scheme.Modules.fromTildeΓ S.X₃
      comm₁₂ := ((tilde.adjunction (R := R)).counit.naturality S.f).symm
      comm₂₃ := ((tilde.adjunction (R := R)).counit.naturality S.g).symm }
  have i₁ : IsIso φ.τ₁ := isIso_fromTildeΓ_iff.2 h₁
  have i₃ : IsIso φ.τ₃ := isIso_fromTildeΓ_iff.2 h₃
  exact isIso_fromTildeΓ_iff.1 (ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ hT hS)

end Tilde

section Closure

/-- **Coherent modules tested on affine open subsets.** The statement that a module sheaf `F` on a
scheme `X` is quasi-coherent (`QC`) and that `Γ(F, U)` is a finite `Γ(X, U)`-module for every affine
open subset `U`. -/
def Coh (F : X.Modules) : Prop :=
  QC F ∧ ∀ U : X.Opens, IsAffineOpen U → Module.Finite Γ(X, U) Γ(F, U)

-- A morphism of module sheaves on sections, as a linear map.
def appLin {F G : X.Modules} (φ : F ⟶ G) (U : X.Opens) : Γ(F, U) →ₗ[Γ(X, U)] Γ(G, U) where
  toFun := φ.app U
  map_add' := map_add _
  map_smul' r x := Scheme.Modules.Hom.app_smul φ r x

/-- **Coherent modules on a locally noetherian scheme.** A module sheaf `F` on a locally noetherian
scheme `X` is coherent (`coherentModule`) if and only if it is quasi-coherent and `Γ(F, U)` is a
finite `Γ(X, U)`-module for every affine open subset `U`. -/
lemma coherentModule_iff [IsLocallyNoetherian X] (F : X.Modules) : coherentModule F ↔ Coh F := by
  rw [coherentModule, isQuasicoherent_iff]
  refine and_congr_right fun _ => ⟨fun h U hU => (h U hU).1, fun h U hU => ⟨h U hU, fun N hN => ?_⟩⟩
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have : Module.Finite Γ(X, U) N := Module.Finite.iff_fg.2 hN
  exact Module.finitePresentation_of_finite _ _

lemma Coh.of_iso {F G : X.Modules} (e : F ≅ G) (h : Coh F) : Coh G := by
  refine ⟨fun U hU => (tilde.functor _).essImage.prop_of_iso
    ((Scheme.Modules.restrictFunctor hU.fromSpec).mapIso e) (h.1 U hU), fun U hU => ?_⟩
  have := h.2 U hU
  refine Module.Finite.of_surjective (appLin e.hom U) fun y => ⟨e.inv.app U y, ?_⟩
  exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) e.inv_hom_id) y)

lemma Coh.kernel [IsLocallyNoetherian X] {F G : X.Modules} (φ : F ⟶ G) (hF : Coh F) (hG : Coh G) :
    Coh (Limits.kernel φ) := by
  refine ⟨fun U hU => (tilde.functor _).essImage.prop_of_iso
    (PreservesKernel.iso (Scheme.Modules.restrictFunctor hU.fromSpec) φ).symm
      (qc_kernel (hF.1 U hU) (hG.1 U hU) _), fun U hU => ?_⟩
  have := hF.2 U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  exact Module.Finite.of_injective (appLin (kernel.ι φ) U) (injective_app_of_mono _ U)

lemma QC.isQuasicoherent {F : X.Modules} (h : QC F) :
    SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) F := (isQuasicoherent_iff F).2 h

lemma Coh.cokernel {F G : X.Modules} (φ : F ⟶ G) (hF : Coh F)
    (hG : Coh G) : Coh (Limits.cokernel φ) := by
  have h1 : QC (Limits.cokernel φ) := fun U hU => (tilde.functor _).essImage.prop_of_iso
    (PreservesCokernel.iso (Scheme.Modules.restrictFunctor hU.fromSpec) φ).symm
      (qc_cokernel (hF.1 U hU) (hG.1 U hU) _)
  refine ⟨h1, fun U hU => ?_⟩
  let S : ShortComplex X.Modules := ShortComplex.mk (Limits.kernel.ι (cokernel.π φ)) (cokernel.π φ)
    (kernel.condition _)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
      mono_f := inferInstanceAs (Mono (kernel.ι _))
      epi_g := by dsimp [S]; infer_instance }
  have h2 : QC S.X₁ := fun U hU => (tilde.functor _).essImage.prop_of_iso
    (PreservesKernel.iso (Scheme.Modules.restrictFunctor hU.fromSpec) (cokernel.π φ)).symm
      (qc_kernel (hG.1 U hU) (h1 U hU) _)
  have := hG.2 U hU
  exact Module.Finite.of_surjective (appLin (cokernel.π φ) U)
    (surjective_of_van hS (acy_of_isAffineOpen S.X₁ h2.isQuasicoherent hU 1 le_rfl))

lemma Coh.ext [IsLocallyNoetherian X] {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : Coh S.X₁) (h₃ : Coh S.X₃) : Coh S.X₂ := by
  refine ⟨fun U hU => qc_ext (hS.map_of_exact (Scheme.Modules.restrictFunctor hU.fromSpec))
    (h₁.1 U hU) (h₃.1 U hU), fun U hU => ?_⟩
  have := h₁.2 U hU
  have := h₃.2 U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have h4 : LinearMap.range (appLin S.f U) = LinearMap.ker (appLin S.g U) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact congr($(congrArg (fun c => Scheme.Modules.Hom.app c U) S.zero) y)
    · intro hx
      have := hS.mono_f
      have h5 : (secEquiv U S.X₂).symm x ≫ S.g = 0 := by
        apply (secEquiv U _).injective
        rw [secEquiv_comp, Equiv.apply_symm_apply]
        refine hx.trans ?_
        rw [secEquiv_eq]
        rfl
      refine ⟨secEquiv U _ (hS.exact.lift _ h5), ?_⟩
      change S.f.app U _ = x
      rw [← secEquiv_comp, hS.exact.lift_f, Equiv.apply_symm_apply]
  have : IsNoetherian Γ(X, U) Γ(S.X₂, U) := isNoetherian_of_range_eq_ker _ _ h4
  infer_instance

lemma Coh.mid [IsLocallyNoetherian X] {A B C D E : X.Modules} {a : A ⟶ B} {b : B ⟶ C}
    {c : C ⟶ D} {d : D ⟶ E} (w₁ : a ≫ b = 0) (w₂ : b ≫ c = 0) (w₃ : c ≫ d = 0)
    (e₁ : (ShortComplex.mk a b w₁).Exact) (e₂ : (ShortComplex.mk b c w₂).Exact)
    (e₃ : (ShortComplex.mk c d w₃).Exact) (hA : Coh A) (hB : Coh B) (hD : Coh D) (hE : Coh E) :
    Coh C := by
  let m : Limits.cokernel a ⟶ C := cokernel.desc a b w₁
  let e : C ⟶ Limits.kernel d := kernel.lift d c w₃
  have hm : Mono m := e₁.mono_cokernelDesc
  have he : Epi e := e₃.epi_kernelLift
  have hmc : m ≫ c = 0 := by
    rw [← cancel_epi (cokernel.π a), ← Category.assoc, cokernel.π_desc, w₂, comp_zero]
  have hme : m ≫ e = 0 := by
    rw [← cancel_mono (kernel.ι d), Category.assoc, kernel.lift_ι, hmc, zero_comp]
  let φ₁ : ShortComplex.mk b c w₂ ⟶ ShortComplex.mk m c hmc :=
    { τ₁ := cokernel.π a
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by simp [m]
      comm₂₃ := by simp }
  let φ₂ : ShortComplex.mk m e hme ⟶ ShortComplex.mk m c hmc :=
    { τ₁ := 𝟙 _
      τ₂ := 𝟙 _
      τ₃ := kernel.ι d
      comm₁₂ := by simp
      comm₂₃ := by simp [e] }
  have : Epi φ₁.τ₁ := inferInstanceAs (Epi (cokernel.π a))
  have : IsIso φ₁.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ₁.τ₃ := inferInstanceAs (Mono (𝟙 _))
  have : Epi φ₂.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso φ₂.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono φ₂.τ₃ := inferInstanceAs (Mono (kernel.ι d))
  have h1 : (ShortComplex.mk m e hme).Exact :=
    (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₂).2
      ((ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ₁).1 e₂)
  exact Coh.ext (S := ShortComplex.mk m e hme) { exact := h1, mono_f := hm, epi_g := he }
    (hA.cokernel a hB) (hD.kernel d hE)

end Closure

section Derived

attribute [local instance] HasDerivedCategory.standard

open DerivedCategory CategoryTheory.Pretriangulated

variable [IsLocallyNoetherian X]

lemma boundedCoherent_iff (M : DerivedCategory X.Modules) : boundedCoherent X M ↔
    (∀ n, Coh ((homologyFunctor X.Modules n).obj M)) ∧
      {n : ℤ | ¬ IsZero ((homologyFunctor X.Modules n).obj M)}.Finite :=
  and_congr_left fun _ => forall_congr' fun _ => coherentModule_iff _

/-- **Bounded coherent objects are closed under extensions.** On a locally noetherian scheme, if the
first and the third object of a distinguished triangle in the derived category of module sheaves are
bounded coherent, then so is the second one. -/
lemma boundedCoherent_ext₂ {T : Triangle (DerivedCategory X.Modules)} (hT : T ∈ distTriang _)
    (h₁ : boundedCoherent X T.obj₁) (h₃ : boundedCoherent X T.obj₃) :
    boundedCoherent X T.obj₂ := by
  rw [boundedCoherent_iff] at h₁ h₃ ⊢
  constructor
  · intro n
    exact Coh.mid _ _ _ (HomologySequence.exact₁ T hT (n - 1) n (by omega))
      (HomologySequence.exact₂ T hT n) (HomologySequence.exact₃ T hT n (n + 1) rfl)
      (h₃.1 _) (h₁.1 _) (h₃.1 _) (h₁.1 _)
  · refine (h₁.2.union h₃.2).subset fun n hn => ?_
    by_contra h4
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h4
    exact hn ((HomologySequence.exact₂ T hT n).isZero_of_both_zeros
      (h4.1.eq_of_src _ _) (h4.2.eq_of_tgt _ _))

/-- **Shifts of bounded coherent objects.** On a locally noetherian scheme, every shift of a bounded
coherent object of the derived category of module sheaves is bounded coherent. -/
lemma boundedCoherent_shift {M : DerivedCategory X.Modules} (h : boundedCoherent X M) (i : ℤ) :
    boundedCoherent X (M⟦i⟧) := by
  rw [boundedCoherent_iff] at h ⊢
  have e : ∀ n, (homologyFunctor X.Modules n).obj (M⟦i⟧) ≅
      (homologyFunctor X.Modules (i + n)).obj M := fun n =>
    ((homologyFunctor X.Modules 0).shiftIso i n (i + n) rfl).app M
  refine ⟨fun n => (h.1 _).of_iso (e n).symm, ?_⟩
  refine (h.2.preimage (f := fun n => i + n) (fun a _ b _ hab => by simpa using hab)).subset ?_
  intro n hn hz
  exact hn (hz.of_iso (e n))

instance instIsClosedUnderIsomorphismsBoundedCoherent :
    (boundedCoherent X).IsClosedUnderIsomorphisms where
  of_iso {M N} e h := by
    rw [boundedCoherent_iff] at h ⊢
    refine ⟨fun n => (h.1 n).of_iso ((homologyFunctor X.Modules n).mapIso e), ?_⟩
    exact h.2.subset fun n hn hz => hn (hz.of_iso ((homologyFunctor X.Modules n).mapIso e.symm))

-- The fibre of a morphism of bounded coherent objects.
lemma exists_fibre {N Q : DerivedCategory X.Modules} (hN : boundedCoherent X N)
    (hQ : boundedCoherent X Q) (x : N ⟶ Q) :
    ∃ (M : DerivedCategory X.Modules) (_ : boundedCoherent X M) (i : M ⟶ N)
      (h : Q ⟶ M⟦(1 : ℤ)⟧), Triangle.mk i x h ∈ distTriang (DerivedCategory X.Modules) := by
  obtain ⟨M, i, h, hT⟩ := distinguished_cocone_triangle₁ x
  refine ⟨M, ?_, i, h, hT⟩
  have h2 := inv_rot_of_distTriang _ hT
  exact boundedCoherent_ext₂ h2 (boundedCoherent_shift hQ (-1)) hN

end Derived

end

end MathlibExt.AlgebraicGeometry.CoherentClosure
